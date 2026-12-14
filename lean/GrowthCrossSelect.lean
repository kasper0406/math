import GrowthCrossFork

/-! Quantitative signed tests for partially fixed coefficient projections. -/
namespace GrowthCross
open Matrix GrowthExact GrowthSpreadNext GrowthFront GrowthChain GrowthRepair GrowthDual Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "r" => (Fintype.card τ : ℝ)

variable (A B C : τ → Matrix ι ι 𝕜)
  (P Q R : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "v" => value A B C P Q R

/-- The selected sets are vertex-disjoint. Read from right to left.
Each projection avoids all labels of all previous sets on its own leg. -/
def Selection (c d u ν : ℝ) (m : ℕ) :=
  ∃ f : Fin m → Fin 4 → τ, ∀ i, ∃ J : Finset τ,
    (∀ j, i < j → ∀ e, f j e ∈ J) ∧ Fork A B C P Q R c d u ν J (f i)

theorem select (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hp : Proj P) (hq : Proj Q) (hr : Proj R)
    {k u c d ν : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) (hc : 0 < c)
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (hd : 1+9*u*k ≤ d/4)
    (ha : GrowthLow.Cap k (P*factors A B C)) (hb : GrowthLow.Cap k (Q*factors B C A))
    (he : GrowthLow.Cap k (R*factors C A B))
    (m : ℕ) (h : 12*k*m < (c*ν)^2*(score A B C P Q R - d*r - c*(∑ t, g t))) :
    Selection A B C P Q R c d u ν m := by
  classical
  induction m with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  | succ m ih =>
    rw [Nat.cast_succ] at h
    obtain ⟨f,hf⟩ := ih (by linarith)
    let e : Fin m × Fin 4 → τ := fun i => f i.1 i.2
    let J := univ.image e
    have hj : (J.card:ℝ) ≤ m*4 := by
      have hh : J.card ≤ m*4 := by
        simpa only [card_univ,Fintype.card_prod,Fintype.card_fin] using
          (card_image_le (f:=e) (s:=univ))
      exact_mod_cast hh
    obtain ⟨f₀,h₀⟩ := GrowthCross.pick A B C P Q R hid hp hq hr hk hu hc hν hν' hd ha hb he J
      (by linarith only [h,hk,mul_le_mul_of_nonneg_left hj hk])
    refine ⟨Fin.cons f₀ f,fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨J,?_,h₀⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact fun hij => (lt_irrefl _ hij).elim
      intro _ a
      rw [Fin.cons_succ]
      exact mem_image_of_mem e (mem_univ (j,a))
    · obtain ⟨S,hs,hj⟩ := hf j
      refine ⟨S,?_,by rw [Fin.cons_succ]; exact hj⟩
      intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · exact fun hij => (Fin.not_lt_zero _ hij).elim
      · simpa only [Fin.cons_succ,Fin.succ_lt_succ_iff] using hs l

theorem select_low (hid : ∑ t, term (A t) (B t) (C t) = 1)
    {k u c d ν : ℝ} (hk : 0 < k) (hu : 0 ≤ u) (hc : 0 < c)
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (hd : 1+9*u*k ≤ d/4)
    (hg : (∑ t, g t) ≤ k*(n^2/8)) (m : ℕ)
    (h : 12*k*m < (c*ν)^2*(5*n^3/8 - d*r - c*(∑ t, g t))) :
    Selection A B C (low A B C k) (low B C A k) (low C A B k) c d u ν m := by
  obtain ⟨hp,htp,hA,_⟩ := low_spec A B C hk hg
  obtain ⟨hq,htq,hB,_⟩ := low_spec B C A hk (by
    simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using hg)
  obtain ⟨hr,htr,hC,_⟩ := low_spec C A B hk (by
    simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using hg)
  have ht : 5*n^3/8 ≤ score A B C (low A B C k) (low B C A k) (low C A B k) := by
    refine le_trans ?_ (retain A B C _ _ _ hid hp hq hr)
    rw [show 5*n^3/8=n*(5*n^2/8) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [htp,htq,htr]) (by positivity)
  exact select A B C _ _ _ hid hp hq hr hk.le hu hc hν hν' hd hA hB hC m
    (h.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub ht le_rfl) le_rfl) (sq_nonneg _)))

theorem select_budget (hid : ∑ t, term (A t) (B t) (C t) = 1)
    {G ν : ℝ} (hG : 0 < G) (hg : (∑ t, g t) ≤ G) (hr : 0 < r)
    (hs : 64*r ≤ n^3) (hν : 0 < ν) (hν' : ν ≤ 1/2) (m : ℕ)
    (h : 49152*G^3*m < ν^2*n^11) :
    let k := 8*G/n^2
    let c := n^3/(16*G)
    let d := n^3/(16*r)
    let u := (d-4)/(36*k)
    Selection A B C (low A B C k) (low B C A k) (low C A B k) c d u ν m := by
  intro k c d u
  have hn : 0 < n := by
    by_contra! h
    have hh : n=0 := le_antisymm h (by positivity)
    rw [hh,zero_pow (by decide : 3 ≠ 0)] at hs
    linarith
  have hk : 0 < k := by unfold k; positivity
  have hc : 0 < c := by unfold c; positivity
  have hd : 4 ≤ d := by
    unfold d
    rw [le_div_iff₀ (by positivity)]
    linarith only [hs]
  have hu : 0 ≤ u := div_nonneg (by linarith only [hd]) (by positivity)
  have he : 1+9*u*k = d/4 := by unfold u; field_simp; ring
  have hg' : (∑ t, g t) ≤ k*(n^2/8) := hg.trans_eq (by unfold k; field_simp)
  refine select_low A B C hid hk hu hc hν hν' he.le hg' m ?_
  have h₁ : c*(∑ t, g t) ≤ n^3/16 :=
    (mul_le_mul_of_nonneg_left hg hc.le).trans_eq (by unfold c; field_simp)
  have h₂ : d*r = n^3/16 := by unfold d; field_simp
  have h₃ : 12*k*m < (c*ν)^2*(n^3/2) := by
    unfold k c
    field_simp
    linarith only [h]
  exact h₃.trans_le (mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) (sq_nonneg _))

omit [Fintype τ] in
/-- Either a single partner has all three fixed correlations, or
there are three distinct partners, each with a different pair of legs. -/
theorem fork_shape {c d u ν : ℝ} {J : Finset τ} {f : Fin 4 → τ}
    (h : Fork A B C P Q R c d u ν J f) :
    (∃ i : Fin 4, i ≠ 0 ∧ f i ≠ f 0 ∧
      u < corr (direction P (A (f 0))) (A (f i)) ∧
      u < corr (direction Q (B (f 0))) (B (f i)) ∧
      u < corr (direction R (C (f 0))) (C (f i))) ∨
    (f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3 ∧ f 2 ≠ f 3) := by
  obtain ⟨_,_,L,N,H,_,_,_,_,_,_,_,h₁,h₂,h₃⟩ := h
  obtain ⟨hx,_,ha,hb,_⟩ := h₁
  obtain ⟨hy,_,hb',he,_⟩ := h₂
  obtain ⟨hz,_,he',ha',_⟩ := h₃
  by_cases hxy : f 1 = f 2
  · exact Or.inl ⟨1,by decide,Ne.symm hx,ha,hb,by rw [hxy]; exact he⟩
  by_cases hxz : f 1 = f 3
  · exact Or.inl ⟨1,by decide,Ne.symm hx,ha,hb,by rw [hxz]; exact he'⟩
  by_cases hyz : f 2 = f 3
  · exact Or.inl ⟨2,by decide,Ne.symm hy,by rw [hyz]; exact ha',hb',he⟩
  exact Or.inr ⟨hx,hy,hz,hxy,hxz,hyz⟩

#print axioms fork_shape
#print axioms select_low
#print axioms select_budget
end
end GrowthCross
