import SmithSkewLine

/-! Fractional distribution of the separating role across binary legs. -/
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

theorem charge (P Q : ∀ l, Probe (B l) K)
    (hp : ∀ l, Works (M l) (z l) (q l) (x l) (P l))
    (hk : ∀ l, (P l).line (M l) (y l) = 0)
    (hq : ∀ l, Works (M l) (z l) (q l) (x l) (Q l))
    (ha : 1 ≤ ∑ l, (p l).w 0)
    (hs : Balanced s d q) {b : ℝ}
    (hb : ∀ e, union ((grid (fun _ : L => Bit)).prod s) (times (pair x y) d) M e ≠ 0 →
      b ≤ ∑ l,z l (e l)) :
    b ≤ ∑ l, ((p l).w 0 * (P l).fee (q l) + (p l).w 1 * (Q l).fee (q l)) := by
  have ht (l) : (p l).w 0 + (p l).w 1 = 1 := by
    simpa only [Fin.sum_univ_two] using (p l).total
  simp_rw [show ∀ l,(p l).w 1 = 1 - (p l).w 0 from fun l => by linarith only [ht l]]
  apply cover _ _ _ (fun l => (p l).nn 0)
    (fun l => by linarith only [ht l,(p l).nn 1]) ha
  intro S h
  let R (l : L) := if l ∈ S then P l else Q l
  have hw (l) : Works (M l) (z l) (q l) (x l) (R l) := by
    unfold R
    split
    · exact hp l
    exact hq l
  obtain ⟨i,hi⟩ := h
  have hh : (R i).line (M i) (y i) = 0 := by simp [R,hi,hk]
  refine (fee R hw ⟨i,hh⟩ hs hb).trans_eq (sum_congr rfl fun l _ => ?_)
  by_cases hl : l ∈ S <;> simp [R,hl]

theorem product (hxy : ∀ l, Good (p l) (x l) (y l))
    (hyx : ∀ l, Good (p l) (y l) (x l))
    (ha : 1 ≤ ∑ l, (p l).w 0)
    (hs : Balanced s d q) :
    Balanced ((grid (fun _ : L => Bit)).prod s) (times (pair x y) d) (paired p q) := by
  intro W hw
  apply carries_iff.mpr
  intro f b hb
  choose P Q hp hk hq ht using fun l => split (hw l) (hxy l) (f l)
  choose R S hr hj hu hv using fun l => split (hw l) (hyx l) (f l)
  have he : pair x y = pair y x := by ext i e; exact add_comm _ _
  have hx := charge P S hp hk hu ha hs hb
  rw [he] at hb
  have hy := charge R Q hr hj hq ha hs hb
  have h1 := sum_le_sum (s:=univ) (fun l _ => ht l)
  have h2 := sum_le_sum (s:=univ) (fun l _ => hv l)
  simp only [sum_add_distrib,paired] at hx hy h1 h2 ⊢
  linarith

#print axioms charge
#print axioms product
end
end SmithMixed.Flag.Joint.Skew
