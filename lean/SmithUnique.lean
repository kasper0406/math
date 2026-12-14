import SmithResponse

/-! All bond responses determine the vertex tables up to scalar factors
with product one. This includes disconnected presentations. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

variable {e : E} {side : V → Bool} {m : ℕ}

variable (S : Tables K owner r Q) (N : Bonds K r)


def pin (σ : Label r) : Bonds K r :=
  fun f => Matrix.single (σ (f,false)) (σ (f,true)) 1

omit [∀ x, Fintype (Q x)] [DecidableEq V] in
theorem evaluate_pin (σ : Label r) (a : ∀ x, Q x) :
    evaluate owner r T (pin (K:=K) r σ) a = ∏ x, T x (a x,fun h => σ h.val) := by
  unfold evaluate
  rw [sum_eq_single σ]
  · simp [pin]
  · intro τ _ h
    obtain ⟨⟨f,b⟩,hf⟩ := Function.ne_iff.mp h
    have hz : pin (K:=K) r σ f (τ (f,false)) (τ (f,true)) = 0 := by
      apply Matrix.single_apply_of_ne
      intro he
      cases b
      · exact hf he.1.symm
      · exact hf he.2.symm
    rw [prod_eq_zero (mem_univ f) hz,mul_zero]
  · simp

omit [∀ x, Fintype (Q x)] [DecidableEq V] in
theorem product_of_responses
    (he : ∀ P, evaluate owner r T P = evaluate owner r S P)
    (u : ∀ x, Slot (Q x) (Width owner r x)) :
    (∏ x, T x (u x)) = ∏ x, S x (u x) := by
  let a := fun x => (u x).1
  let b := fun x => (u x).2
  obtain ⟨σ,hσ⟩ := (byVertex owner r).surjective b
  have ht (x : V) : (a x,fun h : Ends owner x => σ h.val) = u x := by
    change (a x, byVertex owner r σ x) = _
    rw [hσ]
  have h := congrFun (he (pin r σ)) a
  simpa only [evaluate_pin,ht] using h

omit [Fintype E] [DecidableEq E] [∀ x, Fintype (Q x)] in
private theorem factor_scalars
    (he : ∀ u : ∀ x, Slot (Q x) (Width owner r x),
      (∏ x, T x (u x)) = ∏ x, S x (u x))
    (ht : ∀ x, ∃ i, T x i ≠ 0) :
    ∃ c : V → K, (∏ x, c x) = 1 ∧ ∀ x j, S x j = c x * T x j := by
  choose i hi using ht
  have h₀ : (∏ x, T x (i x)) ≠ 0 := prod_ne_zero_iff.mpr fun x _ => hi x
  refine ⟨fun x => S x (i x) / T x (i x),?_,fun x j => ?_⟩
  · rw [prod_div_distrib,← he i,div_self h₀]
  let a := ∏ y ∈ univ.erase x, T y (i y)
  let b := ∏ y ∈ univ.erase x, S y (i y)
  have hc : T x (i x) * a = S x (i x) * b := by
    unfold a b
    rw [mul_prod_erase _ (fun y => T y (i y)) (mem_univ x),
      mul_prod_erase _ (fun y => S y (i y)) (mem_univ x),he i]
  have hb : b ≠ 0 := right_ne_zero_of_mul (show S x (i x) * b ≠ 0 by
    rw [← hc]
    unfold a
    rwa [mul_prod_erase _ (fun y => T y (i y)) (mem_univ x)])
  have hj : T x j * a = S x j * b := by
    have h := he (Function.update i x j)
    rw [← mul_prod_erase _ _ (mem_univ x),← mul_prod_erase _ (fun y =>
      S y (Function.update i x j y)) (mem_univ x),Function.update_self] at h
    have hx (U : Tables K owner r Q) :
        (∏ y ∈ univ.erase x, U y (Function.update i x j y)) =
        ∏ y ∈ univ.erase x, U y (i y) :=
      prod_congr rfl fun y hy => by rw [Function.update_of_ne (mem_erase.mp hy).1]
    rw [hx,hx] at h
    exact h
  field_simp [hi x]
  apply mul_right_cancel₀ hb
  linear_combination (T x j) * hc - (T x (i x)) * hj

omit [∀ x, Fintype (Q x)] in
theorem FullCuts.unique (h : FullCuts owner r T M) (hr : ∀ f, 0 < r f)
    (he : evaluate owner r T M = evaluate owner r S N)
    (a : ∀ x, Q x) (ha : evaluate owner r T M a ≠ 0) :
    ∃ (G : Moves K r) (c : V → K), moveBonds r M G = N ∧ (∏ x, c x) = 1 ∧
      ∀ x j, S x j = c x * move owner r T G x j := by
  obtain ⟨G,hn,hs⟩ := FullCuts.responses owner r T M S N h hr he
  have hm : evaluate owner r (move owner r T G) N a ≠ 0 := by rw [hs,← he]; exact ha
  obtain ⟨c,hc,hv⟩ := factor_scalars owner r _ S
    (product_of_responses owner r _ S hs) (nonzero_data owner r _ _ a hm).1
  exact ⟨G,c,hn,hc,hv⟩

end
end SmithGauge
