import GrowthCircuitSigns

/-! Crop to a dyadic side for flattening, then lift back to the
original side using the eight-seed binary equality test. -/
namespace GrowthCircuit
open Finset Matrix GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {H J A 𝕜 : Type} [RCLike 𝕜] [Fintype H] [Fintype J] [DecidableEq H]
  [DecidableEq J] [Fintype A]

def crop (f : J ↪ H) (X : A → Matrix H H 𝕜) (t : A) := (X t).submatrix f f

omit [Fintype H] [Fintype J] in
theorem crop_exact (f : J ↪ H) (X Y Z : A → Matrix H H 𝕜)
    (hid : ∑ t, term (X t) (Y t) (Z t) = 1) :
    ∑ t, term (crop f X t) (crop f Y t) (crop f Z t) = 1 := by
  ext ⟨i,j,k⟩ ⟨l,m,o⟩ : 1
  have he := congrArg (fun M => M (f i,f j,f k) (f l,f m,f o)) hid
  simpa only [Matrix.sum_apply,term_apply,Matrix.one_apply,crop,submatrix_apply,Prod.mk.injEq,
    f.injective.eq_iff] using he

omit [Fintype A] in
theorem crop_norm (f : J ↪ H) (X : A → Matrix H H 𝕜) (t : A) :
    ‖crop f X t‖ ≤ ‖X t‖ := by
  have hs (g : H → ℝ) (hg : ∀ i, 0 ≤ g i) : ∑ i, g (f i) ≤ ∑ j, g j := by
    rw [← sum_image (f := g) f.injective.injOn]
    exact sum_le_univ_sum_of_nonneg hg
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [GrowthAlignment.rowSquare,GrowthAlignment.rowSquare]
  refine le_trans ?_ (hs (fun i => ∑ j, ‖X t i j‖^2) (fun i => by positivity))
  exact sum_le_sum fun i _ => hs (fun j => ‖X t (f i) j‖^2) (fun j => sq_nonneg _)

theorem crop_price (f : J ↪ H) (X Y Z : A → Matrix H H 𝕜) :
    price (crop f X) (crop f Y) (crop f Z) ≤ price X Y Z := by
  exact sum_le_sum fun t _ => mul_le_mul
    (mul_le_mul (crop_norm f X t) (crop_norm f Y t) (norm_nonneg _) (norm_nonneg _))
    (crop_norm f Z t) (norm_nonneg _) (by positivity)

def character (b i : Bool) : ℂ := if b && i then -1 else 1

theorem char_unit (b i : Bool) : ‖character b i‖ = 1 := by
  unfold character
  split <;> simp

theorem char_sum (i j : Bool) : ∑ b, character b i * character b j = if i=j then 2 else 0 := by
  cases i <;> cases j <;> norm_num [character]

abbrev Quad (A : Type) := A × Bool × Bool × Bool
def extend (f : H ↪ Bool × J) (X : A → Matrix J J ℂ) (t : A) (b c : Bool) :=
  Matrix.of fun i j => character b (f i).1 * character c (f j).1 * X t (f i).2 (f j).2

omit [Fintype H] [Fintype J] in
theorem Uniform.extend {a : ℝ} {X Y Z : A → Matrix J J ℂ} (hu : Uniform a X Y Z)
    (f : H ↪ Bool × J) : ∃ F G K : Quad A → Matrix H H ℂ, Uniform (a/8) F G K := by
  let F (s : Quad A) := GrowthCircuit.extend f X s.1 s.2.1 s.2.2.1
  let G (s : Quad A) := GrowthCircuit.extend f Y s.1 s.2.2.1 s.2.2.2
  let K (s : Quad A) := GrowthCircuit.extend f Z s.1 s.2.2.2 s.2.1
  have ha := hu.1
  have hf := hu.2.2.1
  have hg := hu.2.2.2.1
  have hk := hu.2.2.2.2.1
  refine ⟨F,G,K,by positivity,fun _ => by positivity,?_,?_,?_,?_⟩
  · intro s i j; simp [F,GrowthCircuit.extend,char_unit,hf]
  · intro s i j; simp [G,GrowthCircuit.extend,char_unit,hg]
  · intro s i j; simp [K,GrowthCircuit.extend,char_unit,hk]
  ext ⟨i,j,k⟩ ⟨l,m,o⟩ : 1
  let E (x y : H) := ∑ b, character b (f x).1 * character b (f y).1
  let P (t : A) := X t (f i).2 (f m).2 * (Y t (f j).2 (f o).2 * Z t (f k).2 (f l).2)
  calc
    _ = ((a:ℂ) * ∑ t, P t) * (E i l * (E j m * E k o)) / 8 := by
      rw [mul_sum]
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,term_apply,
        Fintype.sum_prod_type,E,F,G,K,GrowthCircuit.extend,Matrix.of_apply,P,sum_mul]
      simp only [mul_sum,sum_div]
      refine sum_congr rfl fun t _ => sum_congr rfl fun b _ =>
        sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
      push_cast
      ring
    _ = _ := by
      have hh (x y : H) : x=y ↔ (f x).1=(f y).1 ∧ (f x).2=(f y).2 :=
        f.injective.eq_iff.symm.trans (by exact Prod.ext_iff)
      unfold P E
      simp only [hu.game,char_sum,Matrix.one_apply,Prod.mk.injEq,
        hh i l,hh j m,hh k o]
      split_ifs <;> norm_num <;> tauto

#print axioms Uniform.extend
end
end GrowthCircuit
