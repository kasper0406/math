import GrowthSharedLift

/-! Any full universal shared-leg substitution admits a single
recomposition working simultaneously for every list of block scalars. -/
namespace GrowthShared
open Matrix Finset GrowthGadget
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 σ ι τ : Type*} [RCLike 𝕜]
  [Fintype σ] [Fintype ι] [Fintype τ] [DecidableEq σ] [DecidableEq ι] [DecidableEq τ]

omit [Fintype ι] [DecidableEq ι] in
theorem basis_mul (F : Matrix σ ι 𝕜) (h : σ) (i : ι) :
    (basis (𝕜 := 𝕜) h * F) () i = F h i := by
  simp [basis, Matrix.mul_apply,ite_mul]

/-- The source consists of τ copies of a dot product sharing the first
leg within each copy. -/
def source (a : σ → 𝕜) (p : τ × σ) : Atom 𝕜 τ (τ × σ) (τ × σ) :=
  ⟨a p.2 • basis p.1, basis p, basis p⟩

/-- Each label has its own output on the first leg. -/
def target (a : σ → 𝕜) (p : σ × ι) : Atom 𝕜 σ (σ × ι) (σ × ι) :=
  ⟨a p.1 • basis p.1, basis p, basis p⟩

theorem growth_source (a : σ → 𝕜) :
    growth (source (τ := τ) a) = Fintype.card τ * ∑ h, ‖a h‖ := by
  simp [growth,source,mass,basis_unit,norm_smul,Fintype.sum_prod_type]

theorem growth_target (a : σ → 𝕜) :
    growth (target (ι := ι) a) = Fintype.card ι * ∑ h, ‖a h‖ := by
  simp [growth,target,mass,basis_unit,norm_smul,Fintype.sum_prod_type,mul_sum]

theorem target_apply (a : σ → 𝕜) (g h l : σ) (i j : ι) :
    value (target a) ((),(),()) (g,(h,i),(l,j)) =
      if g = h ∧ h = l ∧ i = j then a h else 0 := by
  rw [value_apply, sum_eq_single (h,i)]
  · by_cases hg : g = h
    · simp [target,basis,hg,mul_ite]
    · simp [target,basis,hg,Ne.symm hg]
  · intro p _ hne
    simp [target,basis,hne]
  · simp

def firstMap (x : τ → Row 𝕜 σ) : Matrix τ σ 𝕜 := Matrix.of fun r g => x r () g

def otherMap (Y : τ → σ → Row 𝕜 (σ × ι)) : Matrix (τ × σ) (σ × ι) 𝕜 :=
  Matrix.of fun p q => Y p.1 p.2 () q

variable (x : τ → Row 𝕜 σ) (Y Z : τ → σ → Row 𝕜 (σ × ι))

theorem realizes (he : Full x Y Z) (a : σ → 𝕜) :
    value (push (firstMap x) (otherMap Y) (otherMap Z) ∘ source a) =
      value (target a) := by
  ext ⟨⟨⟩,⟨⟩,⟨⟩⟩ ⟨g,⟨h,i⟩,⟨l,j⟩⟩ : 1
  rw [target_apply,value_apply,Fintype.sum_prod_type]
  simp only [Function.comp_apply,push,source,Matrix.smul_mul,Matrix.smul_apply,
    smul_eq_mul,basis_mul,mul_assoc]
  exact he a g h l i j

omit [DecidableEq τ] [Fintype ι] in
/-- Sections can be read directly from the output equations by fixing
two legs at one of the matched coordinates. -/
theorem sections [Nonempty ι] (he : Full x Y Z) :
    ∃ (U : Matrix σ τ 𝕜) (V W : Matrix (σ × ι) (τ × σ) 𝕜),
      U * firstMap x = 1 ∧ V * otherMap Y = 1 ∧ W * otherMap Z = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let U : Matrix σ τ 𝕜 := Matrix.of fun h r =>
    ∑ k, Y r k () (h,i₀) * Z r k () (h,i₀)
  let V : Matrix (σ × ι) (τ × σ) 𝕜 := Matrix.of fun p q =>
    x q.1 () p.1 * Z q.1 q.2 () p
  let W : Matrix (σ × ι) (τ × σ) 𝕜 := Matrix.of fun p q =>
    x q.1 () p.1 * Y q.1 q.2 () p
  refine ⟨U,V,W,?_,?_,?_⟩
  · ext h g
    have hu := he (fun _ => 1) g h h i₀ i₀
    simp only [one_mul, and_self, and_true] at hu
    simp only [Matrix.mul_apply, U, firstMap, Matrix.of_apply, Finset.sum_mul, Matrix.one_apply]
    simp only [eq_comm (a := h)]
    rw [← hu]
    exact sum_congr rfl fun r _ => sum_congr rfl fun k _ => mul_comm _ _
  · ext ⟨h,i⟩ ⟨g,j⟩
    have hv := he (fun _ => 1) h g h j i
    simp only [one_mul,eq_comm (a := g),eq_comm (a := j),and_self_left] at hv
    simp only [Matrix.mul_apply,V,otherMap,Matrix.of_apply,Fintype.sum_prod_type,
      Matrix.one_apply,Prod.mk.injEq]
    rw [← hv]
    exact sum_congr rfl fun r _ => sum_congr rfl fun k _ => by ring
  · ext ⟨h,i⟩ ⟨g,j⟩
    have hw := he (fun _ => 1) h h g i j
    simp only [one_mul,true_and] at hw
    simp only [Matrix.mul_apply,W,otherMap,Matrix.of_apply,Fintype.sum_prod_type,
      Matrix.one_apply,Prod.mk.injEq,mul_assoc]
    exact hw

/-- Each source term has a label, and each lift has an output label.
Only the coefficient on its first leg varies with the scalar inputs. -/
def label : Copies (τ × σ) (σ × ι) → σ :=
  Sum.elim Prod.snd (Sum.elim Prod.snd (Sum.elim Prod.snd Prod.fst))

def weight {I J K : Type*} (w : 𝕜) (p : Atom 𝕜 I J K) : Atom 𝕜 I J K :=
  ⟨w • p.x,p.y,p.z⟩

/-- After recomposing the source once, all coefficient lists work,
and the cost after the same substitution is the elementary dot cost. -/
theorem universal [Nonempty ι] (he : Full x Y Z) :
    ∃ f : Copies (τ × σ) (σ × ι) → Atom 𝕜 τ (τ × σ) (τ × σ),
      ∀ a : σ → 𝕜,
        let u := fun p => weight (a (label p)) (f p)
        value u = value (source a) ∧
        growth (push (firstMap x) (otherMap Y) (otherMap Z) ∘ u) =
          Fintype.card ι * ∑ h, ‖a h‖ := by
  obtain ⟨U,V,W,hf,hg,hh⟩ := sections x Y Z he
  let D (a : σ → 𝕜) := rebuild (firstMap x) (otherMap Y) (otherMap Z) U V W
    (source a) (target a)
  refine ⟨D (fun _ => 1),?_⟩
  intro a u
  have eq : u = D a := by
    funext p
    rcases p with p|p|p|p <;>
      simp [u,D,rebuild,label,weight,source,target,first,second,third,push,smul_sub,
        Matrix.smul_mul]
  rw [eq]
  unfold D
  refine ⟨value_rebuild _ _ _ _ _ _ _ _ (realizes x Y Z he a), ?_⟩
  rw [growth_rebuild _ _ _ _ _ _ _ _ hf hg hh, growth_target]

#print axioms realizes
#print axioms sections
#print axioms universal
end
end GrowthShared
