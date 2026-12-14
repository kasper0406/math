import SmithBranchSlice
import SmithUniformExample

/-! Uniform balance forces both opposite corners once the first slice
is concentrated. The two corners are simultaneously order-maximal. -/
namespace SmithMixed.Flag.Joint.Branch
open Price Matrix Finset
open scoped Kronecker
noncomputable section

open Rank

variable {K : Type} [Field K]

def fair (_ : Arm) : Law Bit := uniform Bit
def corner (i : Bit) : Label := fun _ => i
def degree (i : Arm) (x : Bit) : ℝ := if i = 0 then - (x.val:ℝ) else x.val

theorem inj (i : Arm) : Function.Injective (degree i) := by
  intro j k
  unfold degree
  split <;> simp [Fin.val_inj]

theorem same {i : Bit} {x : Label} (h : x 0 = i) (h' : x 1 = i) (h'' : x 2 = i) :
    x = corner i := by
  funext j
  fin_cases j
  · exact h
  · exact h'
  exact h''

theorem force {T : Label → K} (hs : Thin T) (h : Carries T fair) :
    T (corner 0) ≠ 0 ∧ T (corner 1) ≠ 0 := by
  constructor
  · intro hn
    let z (l : Arm) (i : Bit) : ℝ := if l = 0 then i.val else 0
    have hh := h.test z 1 (by
      intro x hx
      have h0 : x 0 ≠ 0 := fun he => hx ((same he (hs x hx he).1 (hs x hx he).2) ▸ hn)
      have he : x 0 = 1 := by unfold Bit at *; omega
      simp [z,Arm,he])
    norm_num [fair,uniform,Law.mean,z,Arm,Bit,Fin.sum_univ_succ] at hh
  intro hn
  have hh := h.test (fun l i => -degree l i) 0 (by
    intro x hx
    have he : x 0 = 0 → x 1 = 0 ∧ x 2 = 0 := hs x hx
    have hn' : ¬(x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1) :=
      fun ha => hx ((same ha.1 ha.2.1 ha.2.2) ▸ hn)
    simp [degree,Arm,Fin.sum_univ_succ]
    have hn'' : (x 1).val + (x 2).val ≤ (x 0).val := by unfold Bit at *; omega
    have hle : ((x 1).val:ℝ) + (x 2).val ≤ (x 0).val := by exact_mod_cast hn''
    linarith)
  norm_num [fair,uniform,Law.mean,degree,Arm,Bit,Fin.sum_univ_succ] at hh

theorem exposed {T : Label → K} (hs : Thin T)
    (h : T (corner 0) ≠ 0 ∧ T (corner 1) ≠ 0) (i : Bit) :
    MaximalAt (grid (fun _ : Arm => Bit)) T degree (corner i) := by
  fin_cases i
  · refine ⟨h.1,fun x hx ho => ?_⟩
    have ha := ho 0
    simp [grid,degree,corner] at ha
    have he : x 0 = 0 := by unfold Bit at *; omega
    exact same he (hs x hx he).1 (hs x hx he).2
  refine ⟨h.2,fun x hx ho => ?_⟩
  have ha := ho 1
  have hb := ho 2
  simp [grid,degree,corner] at ha hb
  have he := hs x hx
  have h1 : x 1 ≠ 0 := by intro hf; simp [hf] at ha
  have h2 : x 2 ≠ 0 := by intro hf; simp [hf] at hb
  change x = corner 1
  apply same <;> unfold Bit at * <;> omega

#print axioms force
#print axioms exposed
end
end SmithMixed.Flag.Joint.Branch
