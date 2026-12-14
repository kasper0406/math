import SmithTreeProduct

/-! A rank envelope for the intrinsic finite-place cost. This uses cut
ranks only and can exceed the entropy functional in the adelic comparison. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

open SmithReductionSpectrum

theorem power_identity (n : ℕ) (p : ℝ) :
    power v p (1 : Matrix (Fin n) (Fin n) K) = n := by
  have he : Presents v (1 : Matrix (Fin n) (Fin n) K) (fun _ => 1) := by
    simpa using SmithIdeal.diagonal_presents v (fun _ : Fin n => 1)
  rw [power_presented _ _ _ _ he]
  simp

/-- Uniform power bounds control each individual Smith number. -/
theorem power_from_uniform {n : ℕ} (X : Matrix (Fin n) (Fin n) K) {b : ℝ}
    (h : ∀ a : ℝ, 0 < a → power v a X ≤ b) (p : ℝ) (hp : 0 < p) :
    power v p X ≤ n := by
  obtain ⟨d,hd⟩ := exists_presentation v X
  have he (i) : (v (d i) : ℝ) ≤ 1 := by
    by_contra! h'
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt b h'
    have hw := h (↑(k+1 : ℕ)) (by positivity)
    rw [power_presented v _ X d hd] at hw
    have hu := (single_le_sum (f:=fun i => (v (d i) : ℝ)^(↑(k+1 : ℕ) : ℝ))
      (fun i _ => Real.rpow_nonneg (NNReal.coe_nonneg _) _) (mem_univ i)).trans hw
    rw [Real.rpow_natCast,pow_succ] at hu
    exact (not_le_of_gt hk) ((le_mul_of_one_le_right (by positivity) h'.le).trans hu)
  rw [power_presented v p X d hd]
  refine le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) fun i _ =>
    Real.rpow_le_one (NNReal.coe_nonneg _) (he i) hp.le) ?_
  simp

variable (F : (∀ x, Q x) → K)

omit [Fintype V] in
theorem vertex_of_bound {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ}
    {P : Type} [Fintype P] (S : Slot P m → K) (hs : ∃ a, S a ≠ 0)
    {b : ℝ≥0} (hb : ∀ a, v (S a) ≤ b) : vertex v S ≤ Real.log b := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨y,_,hy⟩ := exists_max_image univ (fun j => v (S j)) ⟨a,mem_univ _⟩
  have hp := (v.pos_iff.mpr ha).trans_le (hy a (mem_univ _))
  rw [vertex_of_max v _ y hp (fun j => hy j (mem_univ _))]
  exact Real.log_le_log (NNReal.coe_pos.mpr hp) (NNReal.coe_le_coe.mpr (hb _))

omit [DecidableEq E] in
theorem indicator_le (x₀ : V) {b : ℝ≥0} (hb : ∀ q, v (F q) ≤ b)
    (x : V) (z : Slot (Q x) (Width owner (fun _ => Fintype.card (∀ x, Q x)) x)) :
    v (copies owner (indicator F x₀) x z) ≤ if x₀ = x then b else 1 := by
  apply v.map_sum_le
  intro i _
  unfold indicator
  split_ifs <;> first | exact hb _ | simp

theorem TreeIncidence.upper (h : TreeIncidence owner) (D : E → V → Bool)
    (hd : ∀ e, Separates owner e (D e)) (hp : ∀ e, 0 < p e)
    (i : ∀ x,Q x) (hi : F i ≠ 0) {b : ℝ≥0} (hb : ∀ q, v (F q) ≤ b) :
    treeInf v owner p F ≤ Real.log b + ∑ e, Real.log (cutSizes F D e) / p e := by
  obtain ⟨x₀⟩ := h.inhabited
  let m := Fintype.card (∀ x,Q x)
  let r : E → ℕ := fun _ => m
  let T := copies owner (indicator F x₀)
  let M : Bonds K r := fun _ => 1
  have he : evaluate owner r T M = F := h.evaluate_indicator owner F x₀
  have hn : evaluate owner r T M i ≠ 0 := by rw [he]; exact hi
  let s := cutSizes (evaluate owner r T M) D
  obtain ⟨S,N,hs,_,hv,hz,-⟩ := compress v owner r T M D hd i hn
  have hs' : evaluate owner s S N = F := hs.trans he
  have hm := (nonzero_data owner s S N i (by rw [hs']; exact hi)).2
  refine (treeInf_le_cost v owner s p S N F hp i hi hs').trans ?_
  rw [identity_cost]
  apply add_le_add
  · have h₁ (x) : vertex v (S x) ≤ if x₀ = x then Real.log b else 0 := by
      have hh := vertex_of_bound v (T x) ((nonzero_data owner r T M i hn).1 x)
        (indicator_le v owner F x₀ hb x)
      refine (hv x).trans (hh.trans ?_)
      split <;> simp
    simpa using sum_le_sum (s:=univ) (fun x _ => h₁ x)
  · refine sum_le_sum fun e _ => ?_
    have h₀ (a) (ha : 0 < a) : power v a (N e) ≤ m :=
      (hz e a ha).trans_eq (power_identity v m a)
    have h₁ := power_from_uniform v (N e) h₀ (p e) (hp e)
    rw [← he]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log ((power_pos_iff v _ (hp e) _).mpr (hm e)) h₁) (hp e).le

end
end SmithGauge
