import SmithLiftBoundary

/-! Any nonzero one-degree scalar block suffices, without exceptional
slots. An algebra-valued block may require a readout with endpoints. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {L K E I : Type} [Field K] [Fintype E] [Fintype I] [Fintype L] [DecidableEq L]
    {A : L → Type} [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {n : ℕ} {t : Chart E A} {c : I → E → K} {p : ∀ l, Law (A l)}
    {f b : ∀ l, A l → ℕ}

def scalar (K : Type) [Field K] (A : L → Type) : Changes K K A where
  α _ _ _ := AlgHom.id K K
  β _ _ _ _ := AlgHom.id K K
  read := LinearMap.id
  read_α _ _ _ _ := rfl
  read_β _ _ _ _ _ := rfl

omit [Fintype L] in
theorem scalar_empty : Cov (scalar K A) f (fun _ _ => 0)
    (fun _ : Grid (fun _ => 0) A => 1) := by
  constructor
  · intro l x y i j z hz
    simp [places,scalar]
  intro l x i j hij u
  have he (y : Word 0 (A l)) : Raise i j u y := fun a => Fin.elim0 a
  simp [substitute,he,scalar,Word]

omit [Fintype L] in
theorem scalar_cov {H : Regular n A → K} (h : JointRelations f b H) :
    Cov (scalar K A) f b H := by
  constructor
  · intro l x y i j z hz
    change z^_ * H _ = z^_ * H _
    by_cases h0 : H (Function.update x l y) = 0
    · simp [h0]
    have hc := (h l x).content y h0
    rw [hc i,hc j,add_comm]
  exact fun l x i j hij => (h l x).fixed.invariant i j hij

/-- A single successful evaluation with exact lengths and no auxiliary
slots controls every requested precision. -/
theorem lift_of_one {F : ArrayForm I n A K}
    (hn : 0 < n) (hf : ∀ l, Function.Injective (f l))
    (hd : ∀ l i, (b l i : ℝ) = n * (p l).w i)
    (hF : ∀ j, JointRelations f b (F j))
    (he : contract t c F ≠ 0) : Lift t c p := by
  have hr : Realizes (scalar K A) f t c p n (contract t c F) :=
    ⟨b,F,hd,fun j => scalar_cov (hF j),rfl⟩
  apply hr.lift hn hf scalar_empty
  intro J
  exact ⟨J+1,lt_add_one _,fun _ => Fin.elim0,by simpa [scalar] using pow_ne_zero (J+1) he⟩

#print axioms lift_of_one
end
end SmithMixed.Flag.Joint.Highest
