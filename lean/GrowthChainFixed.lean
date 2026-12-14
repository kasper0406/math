import GrowthChainCover

/-! Quantitative matching via three simultaneous correlation budgets. -/
namespace GrowthChain
open GrowthFront
open Matrix GrowthExact GrowthSpreadNext Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "r" => (Fintype.card τ : ℝ)
variable (A B C : τ → Matrix ι ι 𝕜) (P Q R : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "γ" => ∑ t, growth (A t) (B t) (C t)

-- Local copy of the private finite matching argument in GrowthFrontFixed.
omit [Fintype τ] in
theorem matching_of_cover (E : τ → τ → Prop) {D K : ℝ} (hK : 0 ≤ K)
    (h : ∀ J : Finset τ, (∀ t, t ∉ J → ∀ s, s ∉ J → ¬E t s) → D ≤ J.card*K)
    (m : ℕ) (hm : 2*(m:ℝ)*K < D) : Pairs E m := by
  classical
  induction m with
  | zero => exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i⟩
  | succ m ih =>
    rw [Nat.cast_succ] at hm
    obtain ⟨t,s,he⟩ := ih (by linarith)
    let J := univ.image t ∪ univ.image s
    have hj : (J.card:ℝ) ≤ 2*m := by
      have hh : J.card ≤ m+m := by
        simpa only [card_univ,Fintype.card_fin] using
          (card_union_le (univ.image t) (univ.image s)).trans
            (Nat.add_le_add (card_image_le) (card_image_le))
      rw [two_mul]; exact_mod_cast hh
    have hx : ¬∀ a, a ∉ J → ∀ b, b ∉ J → ¬E a b := by
      intro hh
      linarith only [h _ hh,hm,hK,mul_le_mul_of_nonneg_right hj hK]
    push Not at hx
    obtain ⟨a,ha,b,hb,hab⟩ := hx
    refine ⟨Fin.cons a t,Fin.cons b s,?_⟩
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · refine ⟨hab,?_⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact fun h => (lt_irrefl _ h).elim
      · intro _
        simp only [Fin.cons_succ,Fin.cons_zero]
        have hjt : t j ∈ J := mem_union_left _ (mem_image_of_mem t (mem_univ j))
        have hjs : s j ∈ J := mem_union_right _ (mem_image_of_mem s (mem_univ j))
        exact ⟨fun h => ha (h.symm ▸ hjt),fun h => ha (h.symm ▸ hjs),
          fun h => hb (h.symm ▸ hjt),fun h => hb (h.symm ▸ hjs)⟩
    · refine ⟨by simpa only [Fin.cons_succ] using (he i).1,?_⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact fun h => (Fin.not_lt_zero _ h).elim
      · simpa only [Fin.cons_succ,Fin.succ_lt_succ_iff] using (he i).2 j

open GrowthRepair GrowthDual
open scoped ComplexOrder

/-- The actual spectral cutoff, keeping eigenvalues at most k. -/
def low (k : ℝ) : U :=
  GrowthSpectral.low (Matrix.posSemidef_self_mul_conjTranspose (factors A B C)) k

theorem low_spec {k : ℝ} (hk : 0 < k) (hg : γ ≤ k*(n^2/8)) :
    let P := low A B C k
    Proj P ∧ 7*n^2/8 ≤ RCLike.re P.trace ∧ GrowthLow.Cap k (P*factors A B C) ∧
      Bounded A B C P k := by
  intro P
  let X := factors A B C
  have hp := Matrix.posSemidef_self_mul_conjTranspose X
  have ha : Pᴴ=P := GrowthSpectral.low_adj hp k
  have hi : P*P=P := GrowthSpectral.low_idem hp k
  have he : RCLike.re (X*Xᴴ).trace = γ := by
    rw [trace_mul_comm,Matrix.trace]
    simp only [X,diag_apply,gram_diagonal,map_sum,RCLike.ofReal_re,weights]
  have hw : GrowthLow.Cap k (P*X) := by
    unfold GrowthLow.Cap
    rw [conjTranspose_mul,ha,← Matrix.mul_assoc,Matrix.mul_assoc P]
    exact GrowthSpectral.low_cap_one hp k hk.le
  refine ⟨⟨ha,hi⟩,?_,hw,clip_bound A B C P P ha hi ha hk.le hw⟩
  have ht := le_of_mul_le_mul_left ((GrowthSpectral.high_trace_le hp k).trans (he.le.trans hg)) hk
  change 7*n^2/8 ≤ RCLike.re (1-GrowthSpectral.high hp k).trace
  rw [trace_sub,map_sub,trace_one,RCLike.natCast_re,Fintype.card_prod,Nat.cast_mul]
  linarith only [ht]

/-- Three fixed projectors suffice to force a polynomial number of
disjoint pairs at the simultaneous rank and growth budgets. -/
theorem low_matching (hid : ∑ t, term (A t) (B t) (C t) = 1)
    {k u c d δ : ℝ} (hk : 0 < k) (hu : 0 ≤ u) (hc : 0 ≤ c)
    (hg : γ ≤ k*(n^2/8)) (hd : 1+3*u*k < d)
    (hδ : 0 ≤ δ) (hs : k*δ^3 ≤ c*(d-1-3*u*k)) :
    let P := low A B C (k)
    let Q := low B C A (k)
    let R := low C A B (k)
    Proj P ∧ Proj Q ∧ Proj R ∧
      7*n^2/8 ≤ RCLike.re P.trace ∧ 7*n^2/8 ≤ RCLike.re Q.trace ∧
      7*n^2/8 ≤ RCLike.re R.trace ∧
      ∀ m : ℕ, 2*(m:ℝ)*(3*k) < δ^2*(5*n^3/8-d*r-c*γ) →
        Pairs (strong A B C P Q R c d u) m := by
  intro P Q R
  obtain ⟨hp,htp,_,hA⟩ := low_spec A B C hk hg
  obtain ⟨hq,htq,_,hB⟩ := low_spec B C A hk (by
    simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using hg)
  obtain ⟨hr,htr,_,hC⟩ := low_spec C A B hk (by
    simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using hg)
  refine ⟨hp,hq,hr,htp,htq,htr,?_⟩
  have ht : 5*n^3/8 ≤ score A B C P Q R := by
    refine le_trans ?_ (retain A B C P Q R hid hp hq hr)
    rw [show 5*n^3/8=n*(5*n^2/8) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [htp,htq,htr]) (by positivity)
  refine matching_of_cover _ (by positivity) ?_
  intro J hJ
  exact (mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub ht le_rfl) le_rfl)
    (sq_nonneg δ)).trans
      (cover_bound A B C P Q R hid hp hq hr hk hu hc hδ hd hs hA hB hC J hJ)

/-- Three fixed projectors suffice to force a polynomial number of
disjoint pairs at the simultaneous rank and growth budgets. -/
theorem fixed_matching (hid : ∑ t, term (A t) (B t) (C t) = 1)
    {k u c d δ : ℝ} (hk : 0 < k) (hu : 0 ≤ u) (hc : 0 ≤ c)
    (hg : γ ≤ k*(n^2/8)) (hd : 1+3*u*k < d)
    (hδ : 0 ≤ δ) (hs : k*δ^3 ≤ c*(d-1-3*u*k)) :
    ∃ P Q R : U, Proj P ∧ Proj Q ∧ Proj R ∧
      7*n^2/8 ≤ RCLike.re P.trace ∧ 7*n^2/8 ≤ RCLike.re Q.trace ∧
      7*n^2/8 ≤ RCLike.re R.trace ∧
      ∀ m : ℕ, 2*(m:ℝ)*(3*k) < δ^2*(5*n^3/8-d*r-c*γ) →
        Pairs (strong A B C P Q R c d u) m := by
  exact ⟨_,_,_,low_matching A B C hid hk hu hc hg hd hδ hs⟩

/-- The projections and the thresholds can be chosen from a growth budget
G. All eligible matching sizes then work with this same choice. -/
theorem low_budget (hid : ∑ t, term (A t) (B t) (C t) = 1)
    {G : ℝ} (hG : 0 < G) (hg : γ ≤ G) (hr : 0 < r) (hs : 32*r ≤ n^3) :
    let c := n^3/(16*G)
    let d := n^3/(16*r)
    let u := (d-1)/(6*(8*G/n^2))
    let P := low A B C (8*G/n^2)
    let Q := low B C A (8*G/n^2)
    let R := low C A B (8*G/n^2)
    Proj P ∧ Proj Q ∧ Proj R ∧
      7*n^2/8 ≤ RCLike.re P.trace ∧ 7*n^2/8 ≤ RCLike.re Q.trace ∧
      7*n^2/8 ≤ RCLike.re R.trace ∧
      ∀ m : ℕ, 59373627899904*(m:ℝ)^3*r^2*G^7 < n^31 → Pairs (strong A B C P Q R c d u) m := by
  intro c d u
  have hn : 0 < n := by
    by_contra! h
    have hh : n=0 := le_antisymm h (by positivity)
    rw [hh,zero_pow (by decide : 3 ≠ 0)] at hs
    linarith
  let k := 8*G/n^2
  have hk : 0 < k := by unfold k; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 2 ≤ d := by
    rw [show d = _ from rfl,le_div_iff₀ (by positivity)]
    linarith only [hs]
  have hu : 0 ≤ u := div_nonneg (by linarith) (by positivity)
  have he : 3*u*k=(d-1)/2 := by
    change 3*((d-1)/(6*k))*k=_
    field_simp
    ring
  have h1 : γ ≤ k*(n^2/8) := hg.trans_eq (by unfold k; field_simp)
  let γ₀ := c*(d/4)/k
  have hnγ : 0 ≤ γ₀ := by
    unfold γ₀
    exact div_nonneg (mul_nonneg hc (by linarith)) hk.le
  let δ := γ₀ ^ ((↑(3:ℕ) : ℝ)⁻¹)
  have hδ : 0 ≤ δ := Real.rpow_nonneg hnγ _
  have hrδ : δ^3 = γ₀ := Real.rpow_inv_natCast_pow hnγ (by decide)
  have hsδ : k*δ^3 ≤ c*(d-1-3*u*k) := by
    rw [hrδ,show k*γ₀ = c*(d/4) from mul_div_cancel₀ _ hk.ne',he]
    exact mul_le_mul_of_nonneg_left (by linarith only [hd]) hc
  obtain ⟨hp,hq,ht,h₁,h₂,h₃,hm⟩ := low_matching A B C hid hk hu hc h1
    (by rw [he]; linarith only [hd] : 1+3*u*k < d) hδ hsδ
  refine ⟨hp,hq,ht,h₁,h₂,h₃,fun m h => hm m ?_⟩
  have h2 : d*r=n^3/16 := by unfold d; field_simp
  have h3 : c*γ ≤ n^3/16 :=
    (mul_le_mul_of_nonneg_left hg hc).trans_eq (by unfold c; field_simp)
  have h4 : 2*(m:ℝ)*(3*k) < δ^2*(n^3/2) := by
    by_contra! hne
    have hh := pow_le_pow_left₀ (by positivity) hne 3
    rw [mul_pow,← pow_mul δ,show 2*3=3*2 by decide,pow_mul,hrδ] at hh
    unfold γ₀ k c d at hh
    field_simp at hh
    linarith only [h,hh]
  exact h4.trans_le (mul_le_mul_of_nonneg_left (by linarith only [h2,h3]) (sq_nonneg _))

/-- The projections and the thresholds can be chosen from a growth budget
G. All eligible matching sizes then work with this same choice. -/
theorem budget (hid : ∑ t, term (A t) (B t) (C t) = 1)
    {G : ℝ} (hG : 0 < G) (hg : γ ≤ G) (hr : 0 < r) (hs : 32*r ≤ n^3) :
    let c := n^3/(16*G)
    let d := n^3/(16*r)
    let u := (d-1)/(6*(8*G/n^2))
    ∃ P Q R : U, Proj P ∧ Proj Q ∧ Proj R ∧
      7*n^2/8 ≤ RCLike.re P.trace ∧ 7*n^2/8 ≤ RCLike.re Q.trace ∧
      7*n^2/8 ≤ RCLike.re R.trace ∧
      ∀ m : ℕ, 59373627899904*(m:ℝ)^3*r^2*G^7 < n^31 → Pairs (strong A B C P Q R c d u) m := by
  exact ⟨_,_,_,low_budget A B C hid hG hg hr hs⟩

#print axioms low_matching
#print axioms low_budget
#print axioms fixed_matching
#print axioms budget
end
end GrowthChain
