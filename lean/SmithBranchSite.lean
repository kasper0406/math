import SmithBranchBinary
import SmithOverlapNetwork

/-! Reindexing the binary theorem, and the Smith residue-site certificate. -/
namespace SmithMixed.Flag.Joint.Branch
open Price Matrix Finset
open scoped Kronecker
noncomputable section

variable {K L E I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E]
    {A : L → Type} [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {t : Chart E A} {c : I → E → K} {p : ∀ l, Law (A l)}
    (e : Arm ≃ L)

def pull (t : Chart E A) : Chart E (fun i => A (e i)) where
  ix i := t.ix (e i)
  c := t.c

omit [DecidableEq L] [∀ l, DecidableEq (A l)] [∀ l, Fintype (A l)] in
theorem pull_active (t : Chart E A) (c : I → E → K)
    (M : ∀ i, Matrix (A i) (A i) K) (x : ∀ i,A i) :
    union (pull e t) c (fun j => M (e j)) (fun j => x (e j)) ≠ 0 ↔
      union t c M x ≠ 0 := by
  rw [active, active]
  refine exists_congr fun j => ?_
  have h : act (pull e t) (c j) (fun j => M (e j)) (fun j => x (e j)) =
      act t (c j) M x :=
    sum_congr rfl fun f _ => congrArg (c j f * ·)
      (Equiv.prod_comp e (fun i => M i (x i) (t.ix i f)))
  rw [h]

theorem pull_iff : Balanced (pull e t) c (fun j => p (e j)) ↔ Balanced t c p := by
  constructor
  · intro h M hm
    apply carries_iff.mpr
    intro z b hb
    rw [← Equiv.sum_comp e]
    apply (h (fun j => M (e j)) (fun j => hm (e j))).test (fun j => z (e j))
    intro y
    obtain ⟨x,rfl⟩ := (Equiv.piCongrLeft A e).symm.surjective y
    intro hx
    exact (hb x ((pull_active e t c M x).mp hx)).trans_eq
      (Equiv.sum_comp e (fun i => z i (x i))).symm
  intro h N hn
  obtain ⟨M,rfl⟩ := (Equiv.piCongrLeft (fun i => Matrix (A i) (A i) K) e).symm.surjective N
  have hm (i) : Adapted (p i) (M i) := by
    obtain ⟨j,rfl⟩ := e.surjective i
    exact hn j
  apply carries_iff.mpr
  intro w b hb
  obtain ⟨z,rfl⟩ := (Equiv.piCongrLeft (fun i => A i → ℝ) e).symm.surjective w
  refine le_trans ((h M hm).test z b ?_) (Equiv.sum_comp e (fun i => (p i).mean (z i))).symm.le
  intro x hx
  exact (hb (fun i => x (e i)) ((pull_active e t c M x).mpr hx)).trans_eq
    (Equiv.sum_comp e (fun i => z i (x i)))

#print axioms pull_iff
end
end SmithMixed.Flag.Joint.Branch

namespace SmithGauge
open Price SmithMixed.Flag SmithMixed.Flag.Joint.Branch
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0) [IsAlgClosed (Residue v)]

theorem binary_site {L P Q : Type} [Fintype L] [DecidableEq L] [Fintype P]
    {r s : L → ℕ} {T : Slot P r → Residue v} {U : Slot Q s → Residue v}
    {p : ∀ l, Law (Fin (r l))} {q : ∀ l, Law (Fin (s l))}
    (he : Fintype.card L = 3) (hr : ∀ l, r l = 2)
    (hp : ∀ l i j, (p l).w i = (p l).w j)
    (ht : Balanced v T p) (hu : Balanced v U q) :
    Balanced v (joinTable r s T U) (fun l => joinLaw (p l) (q l)) := by
  have hr' : r = fun _ => 2 := funext hr
  subst r
  let e : Arm ≃ L := Fintype.equivOfCardEq (by simp [Arm,he])
  have hf : (fun i => p (e i)) = fair := by
    funext j
    apply Law.ext_mean
    intro f
    have hh := (p (e j)).total
    rw [Fin.sum_univ_two,hp _ 1 0] at hh
    simp [fair,SmithMixed.Rank.uniform,Law.mean,Bit,Fin.sum_univ_two,hp _ 1 0,
      show (p (e j)).w 0 = 1/2 by linarith]
  have ha := (pull_iff e).mpr (site_balanced v ht)
  rw [hf] at ha
  apply site_product v
  apply (pull_iff e).mp
  have hb := mixed ha ((pull_iff e).mpr (site_balanced v hu))
  rw [← hf] at hb
  exact hb

#print axioms binary_site
end
end SmithGauge
