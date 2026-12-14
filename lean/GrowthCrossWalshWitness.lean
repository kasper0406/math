import GrowthCrossWalshMatched

/-! Rotating the three coefficient lists preserves their common
growth certificate at the lossless level. -/
namespace GrowthCross.Walsh
open Matrix GrowthTriple GrowthFilter GrowthExact GrowthFusion.Filter Finset Real GrowthLatin
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup ι] [Fintype J] [Nonempty J]
local notation "n" => (Fintype.card ι : ℝ)
local notation "m" => (Fintype.card J : ℝ)
local notation "I" => ι × ι
local notation "T" => J × ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "M" => Matrix ι ι ℂ
variable (s : J → ι) (D : Matrix ι ι ℂ)
local notation "A" => (fstLeg (J:=J) D)
local notation "B" => (sndLeg s D)
local notation "C" => (trdLeg s D)
local notation "N" => (Fintype.card ι : ℂ)
local notation "W" => (Fintype.card J : ℂ)

omit [AddCommGroup ι] in
theorem norm_cell (hD : Frame D) (p : I) : ‖cell D p‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  have h := (orth D hD).star.row p
  simp only [conjTranspose_apply,norm_star] at h
  rw [GrowthAlignment.rowSquare,one_pow]
  simpa only [Fintype.sum_prod_type,kroneckerMap_apply,cell,of_apply] using h

omit [Nonempty J] in
theorem price (hD : Frame D) (t : T) : growth (A t) (B t) (C t) = n/m := by
  simp only [growth,fstLeg,sndLeg,trdLeg,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ n/m),norm_cell D hD,mul_one]

omit [AddCommGroup ι] in
theorem move (j : I) :
    column (flat (cell D) j) = (D ⊗ₖ D) * column (flat GrowthFilter.unit j) := by
  ext i k
  simp [flat,cell,GrowthFilter.unit,Matrix.mul_apply,GrowthTriple.column]

omit [AddCommGroup ι] [Nonempty J] in
theorem move_first (t : T) :
    column (flat A t) = (D ⊗ₖ D) * column (flat GrowthLatin.first t) := by
  have he (f : T → I) (a : I → M) :
      column (flat (fun t => ((n/m:ℝ):ℂ) • a (f t)) t) =
        ((n/m:ℝ):ℂ) • column (flat a (f t)) := by ext; rfl
  change column (flat (fun t : T => ((n/m:ℝ):ℂ) • cell D t.2) t) =
      (D ⊗ₖ D) * column (flat (fun t : T => ((n/m:ℝ):ℂ) • GrowthFilter.unit t.2) t)
  rw [he Prod.snd (cell D),he Prod.snd GrowthFilter.unit,move,Matrix.mul_smul]

omit [Nonempty J] in
theorem costs (L P Q : U) (t : T) :
    cost A B C L P Q t = cost GrowthLatin.first (GrowthLatin.second s) (GrowthLatin.third s)
      (L * (D ⊗ₖ D)) (P * (D ⊗ₖ D)) (Q * (D ⊗ₖ D)) t := by
  have h1 : column (flat B t) = (D ⊗ₖ D) * column (flat (GrowthLatin.second s) t) :=
    move D (y s t.1 t.2)
  have h2 : column (flat C t) = (D ⊗ₖ D) * column (flat (GrowthLatin.third s) t) :=
    move D (z s t.1 t.2)
  simp only [cost,h1,h2,move_first,Matrix.mul_assoc]

theorem test (hD : Frame D) : Witness A B C GrowthLatin.prob (log (n^3)) := by
  have hw := GrowthLatin.test s
  refine ⟨hw.1,hw.2.1,?_⟩
  have hh := congrArg (fun Z : U => ‖Z.det‖) (orth D hD).1
  simp only [det_mul,det_conjTranspose,norm_mul,norm_star,det_one,norm_one] at hh
  have hd : ‖(D ⊗ₖ D).det‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rwa [sq,one_pow])
  intro L P Q hl hp hq
  simp only [costs]
  exact hw.2.2 _ _ _ (by rw [det_mul,norm_mul,hl,hd,mul_one])
    (by rw [det_mul,norm_mul,hp,hd,mul_one]) (by rw [det_mul,norm_mul,hq,hd,mul_one])

#print axioms price
#print axioms test
end
end GrowthCross.Walsh
