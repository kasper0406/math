import GrowthGadgetSharp

/-!
Recomposing a source formula before a restriction. Telescoping three
kernel projections leaves one lifted target decomposition. Everything
is finite, with coefficient rows and bilinear (unconjugated) contraction.
-/
namespace GrowthShared
open Matrix Finset
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

abbrev Row (𝕜 I : Type*) := Matrix Unit I 𝕜

structure Atom (𝕜 I J K : Type*) where
  x : Row 𝕜 I
  y : Row 𝕜 J
  z : Row 𝕜 K

variable {𝕜 I J K A B C τ ρ : Type*} [RCLike 𝕜]
  [Fintype I] [Fintype J] [Fintype K] [Fintype A] [Fintype B] [Fintype C]
  [Fintype τ] [Fintype ρ]

def tensor (u : Atom 𝕜 I J K) := u.x ⊗ₖ (u.y ⊗ₖ u.z)

def mass (u : Atom 𝕜 I J K) := ‖u.x‖ * (‖u.y‖ * ‖u.z‖)

def value (u : τ → Atom 𝕜 I J K) := ∑ t, tensor (u t)

def growth (u : τ → Atom 𝕜 I J K) := ∑ t, mass (u t)

/-- Right multiplication on row vectors. -/
def push (F : Matrix I A 𝕜) (G : Matrix J B 𝕜) (H : Matrix K C 𝕜)
    (u : Atom 𝕜 I J K) : Atom 𝕜 A B C :=
  ⟨u.x * F, u.y * G, u.z * H⟩

omit [Fintype I] [Fintype J] [Fintype K] in
theorem value_apply (u : τ → Atom 𝕜 I J K) (i : I) (j : J) (k : K) :
    value u ((),(),()) (i,j,k) =
      ∑ t, (u t).x () i * ((u t).y () j * (u t).z () k) := by
  simp only [value,tensor,Matrix.sum_apply,kronecker_apply]

omit [Fintype A] [Fintype B] [Fintype C] in
theorem value_push (F : Matrix I A 𝕜) (G : Matrix J B 𝕜) (H : Matrix K C 𝕜)
    (u : τ → Atom 𝕜 I J K) :
    value (push F G H ∘ u) = value u * (F ⊗ₖ (G ⊗ₖ H)) := by
  simp only [value,Matrix.sum_mul,push,tensor,Function.comp_apply,mul_kronecker_mul]

/-- Three groups of vanishing terms, then the lifted target. -/
abbrev Copies (τ ρ : Type*) := τ ⊕ τ ⊕ τ ⊕ ρ

theorem count (τ ρ : Type*) [Fintype τ] [Fintype ρ] :
    Fintype.card (Copies τ ρ) = 3 * Fintype.card τ + Fintype.card ρ := by
  simp only [Copies,Fintype.card_sum]
  omega

variable (F : Matrix I A 𝕜) (G : Matrix J B 𝕜) (H : Matrix K C 𝕜)
  (U : Matrix A I 𝕜) (V : Matrix B J 𝕜) (W : Matrix C K 𝕜)
  (u : τ → Atom 𝕜 I J K) (v : ρ → Atom 𝕜 A B C)

def first (p : Atom 𝕜 I J K) : Atom 𝕜 I J K :=
  ⟨p.x - p.x * F * U, p.y, p.z⟩

def second (p : Atom 𝕜 I J K) : Atom 𝕜 I J K :=
  ⟨p.x * F * U, p.y - p.y * G * V, p.z⟩

def third (p : Atom 𝕜 I J K) : Atom 𝕜 I J K :=
  ⟨p.x * F * U, p.y * G * V, p.z - p.z * H * W⟩

def rebuild : Copies τ ρ → Atom 𝕜 I J K :=
  Sum.elim (first F U ∘ u) (Sum.elim (second F G U V ∘ u)
    (Sum.elim (third F G H U V W ∘ u) (push U V W ∘ v)))

theorem telescope (p : Atom 𝕜 I J K) :
    tensor (first F U p) + (tensor (second F G U V p) +
    (tensor (third F G H U V W p) + tensor (push U V W (push F G H p)))) =
    tensor p := by
  ext ⟨⟨⟩,⟨⟩,⟨⟩⟩ ⟨i,j,k⟩ : 1
  simp only [tensor,first,second,third,push,Matrix.add_apply,kronecker_apply,Matrix.sub_apply]
  ring

/-- Rebuilding preserves every source coefficient. No inverse hypotheses
are needed for this identity. -/
theorem value_rebuild (he : value (push F G H ∘ u) = value v) :
    value (rebuild F G H U V W u v) = value u := by
  have hc : value (push U V W ∘ v) = value (push U V W ∘ (push F G H ∘ u)) := by
    rw [value_push,value_push,he]
  change (∑ t, tensor (rebuild F G H U V W u v t)) = _
  simp only [Copies,Fintype.sum_sum_type,rebuild,Sum.elim_inl,Sum.elim_inr]
  unfold value at hc
  rw [hc, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun t _ => telescope F G H U V W (u t)

variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Fintype ρ] [Fintype τ] in
theorem push_lift (hf : U * F = 1) (hg : V * G = 1) (hh : W * H = 1)
    (p : Atom 𝕜 A B C) : push F G H (push U V W p) = p := by
  simp [push,Matrix.mul_assoc,hf,hg,hh]

/-- Each extra term vanishes individually after substitution. Each
specified target term occurs with its original three factors. -/
theorem growth_rebuild (hf : U * F = 1) (hg : V * G = 1) (hh : W * H = 1) :
    growth (push F G H ∘ rebuild F G H U V W u v) = growth v := by
  have h₁ (p : Atom 𝕜 I J K) : mass (push F G H (first F U p)) = 0 := by
    simp [first,mass,push,Matrix.sub_mul,Matrix.mul_assoc,hf]
  have h₂ (p : Atom 𝕜 I J K) : mass (push F G H (second F G U V p)) = 0 := by
    simp [second,mass,push,Matrix.sub_mul,Matrix.mul_assoc,hg]
  have h₃ (p : Atom 𝕜 I J K) : mass (push F G H (third F G H U V W p)) = 0 := by
    simp [third,mass,push,Matrix.sub_mul,Matrix.mul_assoc,hh]
  simp only [growth,Copies,Fintype.sum_sum_type,rebuild,Function.comp_apply,
    Sum.elim_inl,Sum.elim_inr,h₁,h₂,h₃,push_lift F G H U V W hf hg hh,
    sum_const_zero,zero_add]

#print axioms count
#print axioms value_rebuild
#print axioms growth_rebuild
end
end GrowthShared
