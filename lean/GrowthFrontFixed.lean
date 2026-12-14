import GrowthFrontCover

/-! A matching of simultaneous negative overlaps under three fixed
coefficient projections. The projections do not vary with the edges. -/
namespace GrowthFront
open Matrix GrowthExact GrowthSpreadNext Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "r" => (Fintype.card τ : ℝ)
variable (A B C : τ → Matrix ι ι 𝕜) (P Q R : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "γ" => ∑ t, growth (A t) (B t) (C t)

omit [Fintype τ] in
theorem strong_info (hp : Proj P) (hq : Proj Q) (hr : Proj R)
    {c d u : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    {t s : τ} (h : strong A B C P Q R c d u t s) :
    let X := applyP P (A t)
    let Y := applyP Q (B t)
    let Z := applyP R (C t)
    c*‖A t‖ < ‖X‖ ∧ c*‖B t‖ < ‖Y‖ ∧ c*‖C t‖ < ‖Z‖ ∧
    ∃ z ∈ GrowthEigen.nz (GrowthEigen.lift (X*Y*Z)), c^2*d < z.re := by
  intro X Y Z
  have ha := contract _ hp.1 hp.2 (A t)
  have hb := contract _ hq.1 hq.2 (B t)
  have hh := contract _ hr.1 hr.2 (C t)
  have ht := h.1
  unfold value at ht
  have hl := (le_add_of_nonneg_left hd).trans_lt (ht.trans_le (GrowthCut.tri _ _ _))
  have hg : growth X Y Z ≤ growth (A t) (B t) (C t) := by
    unfold X Y Z growth; gcongr
  have hx : c*‖A t‖ < ‖X‖ := by
    by_contra! hne
    refine hl.not_ge ?_
    change ‖X‖*‖Y‖*‖Z‖ ≤ _
    unfold growth
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul (mul_le_mul hne hb (norm_nonneg _) (by positivity)) hh (norm_nonneg _)
      (by positivity)
  have hy : c*‖B t‖ < ‖Y‖ := by
    by_contra! hne
    refine hl.not_ge ?_
    unfold growth
    rw [show c*(‖A t‖*‖B t‖*‖C t‖) = ‖A t‖*(c*‖B t‖)*‖C t‖ by ring]
    exact mul_le_mul (mul_le_mul ha hne (norm_nonneg _) (norm_nonneg _)) hh (norm_nonneg _)
      (by positivity)
  have hz : c*‖C t‖ < ‖Z‖ := by
    by_contra! hne
    refine hl.not_ge ?_
    unfold growth
    rw [show c*(‖A t‖*‖B t‖*‖C t‖) = ‖A t‖*‖B t‖*(c*‖C t‖) by ring]
    exact mul_le_mul (mul_le_mul ha hb (norm_nonneg _) (norm_nonneg _)) hne (norm_nonneg _)
      (by positivity)
  exact ⟨hx,hy,hz,spectral_test _ _ _ hc hd ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hg hc)).trans_lt ht)⟩

def Pairs (E : τ → τ → Prop) (m : ℕ) :=
  ∃ t s : Fin m → τ, ∀ i, E (t i) (s i) ∧ ∀ j, i < j →
    t i ≠ t j ∧ t i ≠ s j ∧ s i ≠ t j ∧ s i ≠ s j

omit [Fintype τ] in
private theorem matching_of_cover (E : τ → τ → Prop) {D K : ℝ} (hK : 0 ≤ K)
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

/-- Three fixed projectors suffice to force a polynomial number of
disjoint pairs at the simultaneous rank and growth budgets. -/
theorem fixed_matching (hid : ∑ t, term (A t) (B t) (C t) = 1)
    {k u c d : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) (hc : 0 ≤ c)
    (hg : γ ≤ k*(n^2/8)) (hd : 1+3*u*k ≤ d) :
    ∃ P Q R : U, Proj P ∧ Proj Q ∧ Proj R ∧
      7*n^2/8 ≤ RCLike.re P.trace ∧ 7*n^2/8 ≤ RCLike.re Q.trace ∧
      7*n^2/8 ≤ RCLike.re R.trace ∧
      ∀ m : ℕ, 2*(m:ℝ)*k^2 < (d-1-3*u*k)*(5*n^3/8-d*r-c*γ) →
        Pairs (strong A B C P Q R c d u) m := by
  obtain ⟨P,hp,htp,_,hA⟩ := clip A B C ∅ hk (by positivity) hg
  obtain ⟨Q,hq,htq,_,hB⟩ := clip B C A ∅ hk (by positivity : 0 ≤ n^2/8)
    (by simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using hg)
  obtain ⟨R,hr,htr,_,hC⟩ := clip C A B ∅ hk (by positivity : 0 ≤ n^2/8)
    (by simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using hg)
  simp only [card_empty,Nat.cast_zero,sub_zero] at htp htq htr
  refine ⟨P,Q,R,hp,hq,hr,by linarith only [htp],by linarith only [htq],by linarith only [htr],?_⟩
  have ht : 5*n^3/8 ≤ score A B C P Q R := by
    refine le_trans ?_ (retain A B C P Q R hid hp hq hr)
    rw [show 5*n^3/8=n*(5*n^2/8) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [htp,htq,htr]) (by positivity)
  refine matching_of_cover _ (sq_nonneg _) ?_
  intro J hJ
  exact (mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub ht le_rfl) le_rfl)
    (by linarith only [hd] : 0 ≤ d-1-3*u*k)).trans
      (cover A B C P Q R hid hp hq hr hk hu hc hd hA hB hC J hJ)

#print axioms strong_info
#print axioms fixed_matching
end
end GrowthFront
