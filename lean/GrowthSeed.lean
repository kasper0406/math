import GrowthSeedMass

/-! Quadratic phases in the input coordinates. The polar map can
depend on the seed, and a common arbitrary modulation can first be removed. -/
namespace GrowthSeed
open Matrix Finset
noncomputable section

variable {H A : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] [Fintype A]
  {χ : H → H → ℂ} {a : ℝ} {X Y Z : A → Matrix H H ℂ}

def tilted (χ : H → H → ℂ) (u : H → ℂ) : Matrix H H ℂ :=
  Matrix.of fun i j => u i * χ j i

omit [AddCommGroup H] [Fintype H] [DecidableEq H] in
theorem tilt_flat {u : H → ℂ} (hu : ∀ i, ‖u i‖ = 1) (hc : ∀ i j, ‖χ i j‖ = 1) :
    Flat (tilted χ u) := fun j x => by simp [tilted,hu,hc]

omit [DecidableEq H] in
theorem Chirp.width {u : H → ℂ} {B : Matrix H H ℂ} {i : H}
    {b : H →+ H} (hc : Chirp χ (fun j => B i j * u j) b)
    [Fintype ↥b.range] :
    ∃ S : Finset H, S.card ≤ Fintype.card ↥b.range ∧
      ∀ x, x ∉ S → (B * tilted χ u) i x = 0 := by
  classical
  let w j := B i j * u j
  have he (x) : (B * tilted χ u) i x = FourierSum χ w x := by
    simp only [Matrix.mul_apply,tilted,Matrix.of_apply,FourierSum,w,mul_assoc]
  by_cases hn : ∃ d, FourierSum χ w d ≠ 0
  · obtain ⟨d,hd⟩ := hn
    let f (z : ↥b.range) := d+z.val
    refine ⟨univ.image f,card_image_le.trans_eq card_univ,?_⟩
    intro x hx
    rw [he]
    by_contra ht
    apply hx
    exact mem_image.mpr ⟨⟨x-d,(hc.support d hd x).mp ht⟩,mem_univ _,add_sub_cancel _ _⟩
  push Not at hn
  exact ⟨∅,by simp,fun x _ => (he x).trans (hn x)⟩

/-- Only one triple of input rows is assumed to have this structure.
No dependence between the three polar maps is required. -/
theorem row_chirps (h : GrowthCircuit.Uniform a X Y Z) (i j k : H)
    (hu : ∀ a b, ‖χ a b‖ = 1) (u v w : H → ℂ)
    (hx : ∀ t, ‖u t‖ = 1) (hy : ∀ t, ‖v t‖ = 1) (hz : ∀ t, ‖w t‖ = 1)
    (b c d : A → H →+ H)
    [∀ s, Fintype ↥(b s).range] [∀ s, Fintype ↥(c s).range] [∀ s, Fintype ↥(d s).range]
    (hX : ∀ s, Chirp χ (fun x => X s i x * u x) (b s))
    (hY : ∀ s, Chirp χ (fun y => Y s j y * v y) (c s))
    (hZ : ∀ s, Chirp χ (fun z => Z s k z * w z) (d s)) :
    (Fintype.card H)^3 ≤ ∑ s, Fintype.card ↥(b s).range *
      (Fintype.card ↥(c s).range * Fintype.card ↥(d s).range) := by
  choose P hp hP using fun s => (hX s).width (B:=X s) (i:=i) (u:=u)
  choose Q hq hQ using fun s => (hY s).width (B:=Y s) (i:=j) (u:=v)
  choose R hr hR using fun s => (hZ s).width (B:=Z s) (i:=k) (u:=w)
  exact (uniform_support h i j k (tilt_flat hx hu) (tilt_flat hy hu) (tilt_flat hz hu)
    P Q R hP hQ hR).trans (sum_le_sum fun s _ => Nat.mul_le_mul (hp s)
      (Nat.mul_le_mul (hq s) (hr s)))

#print axioms row_chirps
#print axioms Labels.quadratic
#print axioms uniform_tail
#print axioms formula
end
end GrowthSeed
