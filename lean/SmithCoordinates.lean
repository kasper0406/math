import SmithBoundary

/-! Synchronize the independent changes of basis on the two ends of each bond
using only physical pivot panels. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

variable {e : E} {side : V → Bool} {m : ℕ}

variable (S : Tables K owner r Q) (N : Bonds K r)


private theorem match_factors {n : ℕ} (L R U V X Y : Matrix (Fin n) (Fin n) K)
    (h : L * X * R = U * Y * V) (hd : (L * X * R).det ≠ 0) :
    ∃ G H : Gauge K n, pair X G H = Y ∧ ∀ Z, L * Z * R = U * pair Z G H * V := by
  have hd' : (U * Y * V).det ≠ 0 := h ▸ hd
  rw [det_mul,det_mul] at hd hd'
  have hu := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (left_ne_zero_of_mul hd'))
  have hv := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hd')
  have hl := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (left_ne_zero_of_mul hd))
  have hr := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hd)
  let A := U⁻¹ * L
  let B := R * V⁻¹
  have ha : IsUnit Aᵀ := by
    rw [isUnit_iff_isUnit_det,det_transpose]
    unfold A
    rw [det_mul,det_nonsing_inv,Ring.inverse_eq_inv]
    exact hu.inv.mul hl
  have hb : IsUnit B := by
    rw [isUnit_iff_isUnit_det]
    unfold B
    rw [det_mul,det_nonsing_inv,Ring.inverse_eq_inv]
    exact hr.mul hv.inv
  let G := ha.unit⁻¹
  let H := hb.unit⁻¹
  have hp (Z) : pair Z G H = A * Z * B := by
    change Aᵀᵀ * Z * B = _
    rw [transpose_transpose]
  refine ⟨G,H,?_,fun Z => ?_⟩
  · rw [hp]
    calc
      _ = U⁻¹ * (L * X * R) * V⁻¹ := by simp only [A,B,Matrix.mul_assoc]
      _ = Y := by rw [h,← Matrix.mul_assoc,← Matrix.mul_assoc,nonsing_inv_mul _ hu,
        one_mul,Matrix.mul_assoc,mul_nonsing_inv _ hv,mul_one]
  · rw [hp,← Matrix.mul_assoc U (A * Z) B,← Matrix.mul_assoc U A Z]
    have h₁ : U * A = L := by unfold A; rw [← Matrix.mul_assoc,mul_nonsing_inv _ hu,one_mul]
    have h₂ : B * V = R := by unfold B; rw [Matrix.mul_assoc,nonsing_inv_mul _ hv,mul_one]
    rw [h₁,Matrix.mul_assoc _ B,h₂]

/-- At every cut, the same pivot data serve for all replacements of the bond. -/
def Aligned (G : Moves K r) : Prop :=
  ∀ f, ∃ d : V → Bool, Separates owner f d ∧
    ∃ a b : Fin (r f) → ∀ x, Q x, (panel owner r T M d a b).det ≠ 0 ∧
      ∀ Z, panel owner r T (Function.update M f Z) d a b =
        panel owner r S (Function.update N f (pair Z (G (f,false)) (G (f,true)))) d a b

omit [∀ x, Fintype (Q x)] [DecidableEq V] in
theorem FullCuts.align (h : FullCuts owner r T M) (hr : ∀ f, 0 < r f)
    (he : evaluate owner r T M = evaluate owner r S N) :
    ∃ G : Moves K r, moveBonds r M G = N ∧ Aligned owner r T M S N G := by
  have localize (f : E) :
      ∃ (g k : Gauge K (r f)), pair (M f) g k = N f ∧
      ∃ d : V → Bool, Separates owner f d ∧
      ∃ a b : Fin (r f) → ∀ x, Q x, (panel owner r T M d a b).det ≠ 0 ∧
        ∀ Z, panel owner r T (Function.update M f Z) d a b =
          panel owner r S (Function.update N f (pair Z g k)) d a b := by
    obtain ⟨d,hc,a,b,hd⟩ := h f
    obtain ⟨L,R,h₁⟩ := cut_factor owner r T M hc hr a b
    obtain ⟨U,W,h₂⟩ := cut_factor owner r S N hc hr a b
    have hu := h₁ (M f)
    have hw := h₂ (N f)
    rw [Function.update_eq_self] at hu hw
    have hd' := hd
    rw [hu] at hd'
    rw [he,hw] at hu
    obtain ⟨g,k,hg,hk⟩ := match_factors _ _ _ _ _ _ hu.symm hd'
    exact ⟨g,k,hg,d,hc,a,b,hd,fun Z => (h₁ Z).trans ((hk Z).trans (h₂ _).symm)⟩
  choose g k hk using localize
  let G : Moves K r := fun f => if f.2 then k f.1 else g f.1
  exact ⟨G,funext fun f => (hk f).1,fun f => (hk f).2⟩

end
end SmithGauge
