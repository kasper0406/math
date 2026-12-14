import GrowthJointLaw

/-! Simultaneous rank bounds for both pairs of physical factors. -/
namespace GrowthJoint
open Matrix GrowthAlignment GrowthSpread GrowthChord Finset GrowthExact GrowthSpreadNext
  GrowthFraction GrowthLens GrowthSigned
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {τ : Type} [Fintype τ]

section Image
variable {𝕜 : Type} [RCLike 𝕜] {I K : Type} [Fintype I] [Fintype K]

omit [Fintype τ] [Fintype K] in
theorem dim_comp (u : τ → I → 𝕜) (e : K → I) (s : Finset τ) :
    dim (fun t k => u t (e k)) s ≤ dim u s := by
  let L : (I → 𝕜) →ₗ[𝕜] K → 𝕜 :=
    { toFun := fun x k => x (e k)
      map_add' := by intro x y; rfl
      map_smul' := by intro a x; rfl }
  have he : space (fun t k => u t (e k)) s = (space u s).map L := by
    unfold space
    rw [Submodule.map_span,Set.image_image]
    rfl
  unfold dim
  rw [he]
  exact Nat.cast_le.mpr (Submodule.finrank_map_le L _)
end Image

variable {𝕜 : Type} [RCLike 𝕜] {ι σ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype σ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "D" => Double ι
local notation "T" => target ι 𝕜
variable (B C : τ → Matrix ι ι 𝕜) (F G : σ → Matrix ι ι 𝕜)
local notation "Y" => frame B C (fun _ => 1)
local notation "Z" => frame F G (fun _ => 1)
variable (A : τ → Matrix ι ι 𝕜) (E : σ → Matrix ι ι 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "h" => (fun s => growth (E s) (F s) (G s))
local notation "Cap" => (fun p : τ × σ => g (Prod.fst p) * h (Prod.snd p) * corr A E (Prod.fst p) (Prod.snd p))

def leftSize (S : Finset (τ × σ)) :=
  dim (fun i : τ × σ => fun x : ι × ι => unitFactor (B i.1) x.1 x.2) S *
  dim (fun i : τ × σ => fun x : ι × ι => star (unitFactor (G i.2) x.1 x.2)) S

def rightSize (S : Finset (τ × σ)) :=
  dim (fun i : τ × σ => fun x : ι × ι => unitFactor (F i.2) x.1 x.2) S *
  dim (fun i : τ × σ => fun x : ι × ι => star (unitFactor (C i.1) x.1 x.2)) S

theorem subspaces {p c : τ × σ → ℝ} (hl : Law (vectors B G) c p) (hr : Law (right C F) c p)
    (S : Finset (τ × σ)) :
    n^4 * ∑ i ∈ S, p i ≤ min (leftSize B G S) (rightSize C F S) := by
  refine le_min (GrowthFraction.subspaces hl S) ?_
  have hd : n^4 = (Fintype.card D : ℝ) := by
    simp only [Double,Fintype.card_prod,Nat.cast_mul]
    ring
  let u := fun i : τ × σ => fun x : ι × ι => unitFactor (F i.2) x.1 x.2
  let v := fun i : τ × σ => fun x : ι × ι => star (unitFactor (C i.1) x.1 x.2)
  let e := fun x : D => ((x.1.1,x.2.1),(x.1.2,x.2.2))
  rw [hd]
  exact (hr.2.2 S).trans ((dim_comp (fun i (x : D) => u i x.1 * v i x.2) e S).trans
    (rectangle u v S))

#print axioms dim_comp
#print axioms subspaces
end
end GrowthJoint
