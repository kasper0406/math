import SmithBiasedSite
import SmithBranchBinary
import SmithTensorSplit

/-! Transporting one or more passive mixtures by adapted bases. -/
namespace SmithMixed.Flag.Joint.Biased
open Price Matrix Finset Bridge
noncomputable section

open scoped Kronecker
open Branch Rank
variable {K E I : Type} [Field K] [Fintype E]
    {t : Chart E (fun _ : Arm => Bit)} {c : I → E → K}
    {p : Arm → Law Bit}
variable {F J : Type} [Fintype F] [Fintype I] {B : Arm → Type}
    [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}

structure Skew (p : Arm → Law Bit) : Prop where
  low : 0 < (p 0).w 0
  lt : (p 0).w 0 < (p 0).w 1
  left : p 1 = fair 1
  right : p 2 = fair 2

theorem total (p : Arm → Law Bit) : (p 0).w 0 + (p 0).w 1 = 1 := by
  simpa only [Fin.sum_univ_two] using (p 0).total

theorem Skew.adapt (hp : Skew p) (G : Arm → Mat K) (hg : ∀ l,(G l).det ≠ 0)
    (hu : G 0 1 0 = 0) : ∀ i,Adapted (p i) (G i) := by
  intro i
  refine ⟨hg i,fun x y h => ?_⟩
  fin_cases i
  · fin_cases x <;> fin_cases y <;> first | exact le_rfl | exact hp.lt.le | exact (h hu).elim
  · change (p 1).w _ ≤ (p 1).w _; rw [hp.left]; exact le_rfl
  change (p 2).w _ ≤ (p 2).w _
  rw [hp.right]
  exact le_rfl

omit [Fintype I] in
theorem move (G : Arm → Mat K) (hg : ∀ i,Adapted (p i) (G i))
    (h : Balanced (cube.prod s) (times (post t c G) d) (paired p q)) :
    Balanced (t.prod s) (times c d) (paired p q) := by
  intro M hm
  let V (l : Arm) : Matrix (Bit × B l) (Bit × B l) K := G l ⊗ₖ 1
  have hv (l) : Adapted (paired p q l) (V l) := by
    refine ⟨?_,?_⟩
    · have he : V l * ((G l)⁻¹ ⊗ₖ (1 : Matrix (B l) (B l) K)) = 1 := by
        unfold V
        rw [← mul_kronecker_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hg l).1),
          Matrix.one_mul,one_kronecker_one]
      exact det_ne_zero_of_right_inverse he
    intro i j hne
    have he : i.2 = j.2 := by by_contra hn; simp [V,hn] at hne
    have hn : G l i.1 j.1 ≠ 0 := by intro h; simp [V,h] at hne
    simp only [paired,Law.prod,he]
    exact mul_le_mul_of_nonneg_right ((hg l).2 _ _ hn) ((q l).nn _)
  let W := fun l => M l * (V l)⁻¹
  apply carries_iff.mpr
  intro z b hb
  refine (h W (fun l => adapted_mul_inv (hm l) (hv l))).test z b ?_
  intro x hx
  obtain ⟨j,hj⟩ := active.mp hx
  refine hb _ (active.mpr ⟨j,?_⟩)
  unfold times post at hj
  rw [twisted] at hj
  have ha (l) : W l * (G l ⊗ₖ (1 : Matrix (B l) (B l) K)) = M l := by
    change M l * (V l)⁻¹ * V l = _
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hv l).1),Matrix.mul_one]
  simp only [ha] at hj
  exact hj

theorem pick {w : I → K}
    (h : Balanced (t.prod s) (times (fun _ : Unit => blend c w) d) (paired p q)) :
    Balanced (t.prod s) (times c d) (paired p q) := by
  intro M hm
  apply carries_iff.mpr
  intro z b hb
  refine (h _ hm).test z b ?_
  intro x hx
  obtain ⟨j,hj⟩ := active.mp hx
  exact hb _ (active_mix (u := w) (j := j.2) hj)

#print axioms move
end
end SmithMixed.Flag.Joint.Biased
