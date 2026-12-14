import GrowthCircuit

/-! Transform the three free coordinates after fixing the three rows.
The tests may depend on the rows, even jointly. -/
namespace GrowthSeed
open Matrix Finset GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 H A I J K : Type} [RCLike 𝕜] [Fintype H] [DecidableEq H] [Fintype A]

def Exact (c : A → 𝕜) (X Y Z : A → Matrix H H 𝕜) : Prop :=
  ∀ i j k l m o, ∑ s, c s * (X s i m * (Y s j o * Z s k l)) =
    if i = l ∧ j = m ∧ k = o then 1 else 0

omit [Fintype H] in
theorem of_formula (X Y Z : A → Matrix H H 𝕜)
    (hid : ∑ s, term (X s) (Y s) (Z s) = 1) : Exact (fun _ => 1) X Y Z := by
  intro i j k l m o
  have he := congrArg (fun M => M (i,j,k) (l,m,o)) hid
  simpa only [one_mul,Matrix.sum_apply,term_apply,Matrix.one_apply,Prod.mk.injEq] using he

omit [Fintype H] in
theorem of_uniform {X Y Z : A → Matrix H H ℂ} {a : ℝ} (hu : GrowthCircuit.Uniform a X Y Z) :
    Exact (fun _ => (a:ℂ)) X Y Z := by
  intro i j k l m o
  rw [← mul_sum,hu.game]

def spec (U : Matrix H I 𝕜) (B : Matrix H H 𝕜) (i : H) (x : I) := (B * U) i x

variable {X Y Z : A → Matrix H H 𝕜} {c : A → 𝕜}

/-- A point mass in the three free coordinates, tested on arbitrary
products. No orthogonality or square-matrix condition on the tests. -/
theorem Exact.test (he : Exact c X Y Z) (i j k : H)
    (U : Matrix H I 𝕜) (V : Matrix H J 𝕜) (W : Matrix H K 𝕜) (x : I) (y : J) (z : K) :
    ∑ s, c s * (spec U (X s) i x * (spec V (Y s) j y * spec W (Z s) k z)) =
      U j x * (V k y * W i z) := by
  calc
    _ = ∑ s, ∑ p : H × H × H,
        c s * (X s i p.1 * (Y s j p.2.1 * Z s k p.2.2)) *
          (U p.1 x * (V p.2.1 y * W p.2.2 z)) := by
      simp only [Fintype.sum_prod_type,spec,Matrix.mul_apply,sum_mul]
      simp only [mul_sum]
      exact sum_congr rfl fun s _ => sum_congr rfl fun m _ =>
        sum_congr rfl fun o _ => sum_congr rfl fun l _ => by ring
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_mul,he _ _ _ _ _ _,Fintype.sum_prod_type,ite_mul,one_mul,zero_mul]
      simp [ite_and,sum_ite_irrel]

def Flat (U : Matrix H I 𝕜) : Prop := ∀ j x, ‖U j x‖ = 1

def price (c : A → 𝕜) (B : A → Matrix H H 𝕜) (U : H → Matrix H I 𝕜)
    (s : A) (p : H × I) := ‖c s‖ * ‖spec (U p.1) (B s) p.1 p.2‖

def row (B : A → Matrix H H 𝕜) (U : Matrix H I 𝕜) (i : H) (s : A) (x : I) :=
  ‖spec U (B s) i x‖

theorem Exact.major (he : Exact c X Y Z) (i j k : H)
    {U : Matrix H I 𝕜} {V : Matrix H J 𝕜} {W : Matrix H K 𝕜}
    (hu : Flat U) (hv : Flat V) (hw : Flat W) (x : I) (y : J) (z : K) :
    1 ≤ ∑ s, ‖c s‖ * (row X U i s x * (row Y V j s y * row Z W k s z)) := by
  have ht := norm_sum_le univ (fun s =>
    c s * (spec U (X s) i x * (spec V (Y s) j y * spec W (Z s) k z)))
  rw [he.test] at ht
  simpa only [row,norm_mul,hu _ _,hv _ _,hw _ _,one_mul] using ht

#print axioms Exact.test
end
end GrowthSeed
