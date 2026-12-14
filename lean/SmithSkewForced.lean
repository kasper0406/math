import SmithSkewFace

/-! A fair bond forces the high-component and total-light conditions
from the balance of a single sum of two product tensors. -/
namespace SmithMixed.Flag.Joint.Skew
open Price Matrix Finset Bridge Branch
open scoped Kronecker
noncomputable section
variable {K L F J : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {x y : L → Bit → K}
    {M : ∀ l, Matrix (Bit × B l) (Bit × B l) K}
    {z : ∀ l, Bit × B l → ℝ}

variable (h : Balanced (grid (fun _ : L => Bit)) (pair x y) p)
    (o : L) (ho : (p o).w 0 = (p o).w 1)

omit [Fintype L] in
theorem change (H : Mat K) (hh : Adapted (p o) H) (l : L) :
    Adapted (p l) (if l=o then H else 1) := by
  by_cases he : l=o
  · subst l; simpa using hh
  simpa only [ite_eq_right he] using (block_identity (K:=K) (p l)).adapted

include h ho in
theorem high (l : L) (hl : (p l).w 0 < (p l).w 1) : x l 1 ≠ 0 := by
  intro hx
  have hn : l ≠ o := by intro he; subst l; exact hl.ne ho
  obtain ⟨H,hh,hz⟩ := wipe (y o 0) (y o 1) ho
  let W (a : L) := if a=o then H else 1
  have ht : ∑ j ∈ ({l,o}:Finset L), (p j).w 0 < 1 := by
    have hu (i : L) : (p i).w 0 + (p i).w 1 = 1 := by
      simpa only [Fin.sum_univ_two] using (p i).total
    rw [sum_insert (by simpa using hn),sum_singleton]
    linarith only [hu o,hu l,hl,ho]
  obtain ⟨u,e,he,hf⟩ := face h W (change o H hh) _ ht
  have ha : (W l *ᵥ x l) (e l) = 0 := by simp [W,hn,hf l (by simp),hx]
  have hb : (W o *ᵥ y o) (e o) = 0 := by
    rw [hf o (by simp),show W o = H by simp [W],mulVec,dotProduct,Fin.sum_univ_two]
    exact hz
  cases u
  exact he (by rw [expansion,prod_eq_zero (mem_univ l) ha,prod_eq_zero (mem_univ o) hb,add_zero])

include h ho in
theorem sufficient_mass : 1 ≤ ∑ l,(p l).w 0 := by
  by_contra! hlt
  let Z (v : L → Bit → K) := ∏ l ∈ univ.erase o,v l 1
  let c (i : Bit) := Z x * x o i + Z y * y o i
  obtain ⟨H,hh,hz⟩ := wipe (c 0) (c 1) ho
  let W (a : L) := if a=o then H else 1
  obtain ⟨u,e,he,hf⟩ := face h W (change o H hh) _ hlt
  have ha (v : L → Bit → K) :
      ∏ l, (W l *ᵥ v l) (e l) = (H 1 0 * v o 0 + H 1 1 * v o 1) * Z v := by
    rw [← mul_prod_erase _ _ (mem_univ o),hf o (mem_univ _),
      show W o = H by simp [W],mulVec,dotProduct,Fin.sum_univ_two]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    simp [W,(mem_erase.mp hi).1,hf i (mem_univ _)]
  cases u
  apply he
  rw [expansion,ha,ha]
  unfold c at hz
  linear_combination hz

#print axioms high
#print axioms sufficient_mass
end
end SmithMixed.Flag.Joint.Skew
