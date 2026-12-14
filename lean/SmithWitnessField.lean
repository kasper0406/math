import SmithWitnessSpan

/-! No change in the finite linear test upon extending scalars.
The same standard signed witness works in both fields. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {K K' L E I : Type} [Field K] [Field K'] [Fintype L] [DecidableEq L] [Fintype E]
    {A : L → Type} [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {t : Chart E A} {c : I → E → K} {p : ∀ l, Law (A l)}
    {n : ℕ} {a : L → ℕ} {f w : ∀ l, A l → ℕ}

theorem hit_iff_standard (hf : ∀ l, Function.Injective (f l)) (j : Word n I) (u : Grid a A) :
    Hit t c j u f w ↔ ∃ x : Extended n a A, (∀ l, Standard (f l) (w l) (x l)) ∧
      evaluate t c j u (standardProduct K x) ≠ 0 := by
  constructor
  · rintro ⟨F,hF,he⟩
    rw [← evaluation_apply] at he
    obtain ⟨x,hx,hx'⟩ := hF.extract hf _ (map_zero _)
      (fun X Y b => by
        change evaluationRow t c j u (X - b • Y) = _
        rw [map_sub,map_smul,smul_eq_mul]) he
    exact ⟨x,hx,by rwa [← evaluation_apply]⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨_,prod_relations x hx,h⟩

omit [DecidableEq L] [∀ l, Fintype (A l)] in
theorem map_eval (φ : K →+* K') (j : Word n I) (u : Grid a A) (x : Extended n a A) :
    evaluate t (fun i e => φ (c i e)) j u (standardProduct K' x) =
      φ (evaluate t c j u (standardProduct K x)) := by
  classical
  simp [evaluate,standardProduct,tensorCoeff,alternant,signed,apply_ite φ]

theorem hit_map_iff (φ : K →+* K') (hf : ∀ l, Function.Injective (f l))
    (j : Word n I) (u : Grid a A) :
    Hit t (fun i e => φ (c i e)) j u f w ↔ Hit t c j u f w := by
  simp only [hit_iff_standard hf, map_eval,map_ne_zero_iff _ φ.injective]

theorem sparseRows_map_iff (φ : K →+* K') :
    SparseRows t (fun i e => φ (c i e)) p ↔ SparseRows t c p := by
  rw [sparse_iff,sparse_iff]
  constructor
  · intro h B
    obtain ⟨n,hn,a,f,w,j,u,hw,hh⟩ := h B
    exact ⟨n,hn,a,f,w,j,u,hw,(hit_map_iff φ hw.1 _ _).mp hh⟩
  · intro h B
    obtain ⟨n,hn,a,f,w,j,u,hw,hh⟩ := h B
    exact ⟨n,hn,a,f,w,j,u,hw,(hit_map_iff φ hw.1 _ _).mpr hh⟩

variable [Fintype I] [Nonempty L]

omit [Fintype I] in
theorem SparseRows.geometric (φ : K →+* K') (h : SparseRows t c p)
    (hr : Rational p) (hp : ∀ l i, 0 < (p l).w i) :
    Balanced t (fun i e => φ (c i e)) p :=
  (((sparse_iff.mp ((sparseRows_map_iff φ).mpr h)).alternating.columns.finite
    hr hp).detection).balanced hp

theorem RationalRows.geometric_iff (φ : K →+* K') (h : RationalRows K' L)
    (hr : Rational p) (hp : ∀ l i, 0 < (p l).w i) :
    Balanced t (fun i e => φ (c i e)) p ↔ SparseRows t c p :=
  ⟨fun hb => (sparseRows_map_iff φ).mp (h I E A t _ p hr hp hb),
    fun hs => hs.geometric φ hr hp⟩

#print axioms hit_iff_standard
#print axioms hit_map_iff
#print axioms sparseRows_map_iff
#print axioms SparseRows.geometric
#print axioms RationalRows.geometric_iff
end
end SmithMixed.Flag.Joint.Highest
