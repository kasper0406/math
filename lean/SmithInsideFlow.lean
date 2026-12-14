import SmithInsideComplete

/-! A possibly sparse directed graph suffices. Each edge has its own
binary law and only its tail needs separated blocks. -/
namespace SmithMixed.Flag.Joint.Inside
open Price Matrix Finset Bridge Branch Biased Wide
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {x y : L → Bit → K} {o j : L}

variable {r : Law Bit} [Fintype I]
variable {T : Type} [Fintype T]

def Degrees (p : L → Law Bit) (w : Law T) (X Y : T → L) (R : T → Law Bit) :=
  ∀ l, (p l).w 0 = ∑ t, w.w t * (R t).w 0 *
    ((if l=X t then (1:ℝ) else 0) + (if l=Y t then 1 else 0))

theorem flow_mean (w : Law T) (X Y : T → L) (R : T → Law Bit)
    (hd : Degrees p w X Y R) (hne : ∀ t, X t ≠ Y t)
    (u : L → Bit → ℝ) {b : ℝ} (hb : ∀ t,
      b ≤ (R t).mean (u (X t)) + (R t).mean (u (Y t)) + ∑ i ∈ rest (X t) (Y t), u i 1) :
    b ≤ ∑ l, (p l).mean (u l) := by
  let base := ∑ i, u i 1
  let D := fun i => u i 0 - u i 1
  have he (t : T) : w.w t * (b-base) ≤ w.w t * (R t).w 0 * (D (X t) + D (Y t)) := by
    have hh := hb t
    rw [bit_mean,bit_mean] at hh
    unfold base D
    rw [sum_rest (hne t) (fun i => u i 1)]
    linarith only [mul_le_mul_of_nonneg_left hh (w.nn t)]
  have hs := sum_le_sum (s:=univ) (fun t _ => he t)
  rw [← Finset.sum_mul,w.total,one_mul] at hs
  have hD : ∑ l, (p l).w 0 * D l = ∑ t, w.w t * (R t).w 0 * (D (X t) + D (Y t)) := by
    unfold Degrees at hd
    simp_rw [hd,Finset.sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    simp [mul_add,add_mul,sum_add_distrib,ite_mul,mul_ite]
  simp_rw [bit_mean,sum_add_distrib]
  exact sub_le_iff_le_add'.mp (hs.trans_eq hD.symm)

theorem flow (w : Law T) (X Y : T → L) (R : T → Law Bit)
    (hd : Degrees p w X Y R) (hne : ∀ t, X t ≠ Y t)
    (hord : ∀ t, (R t).w 0 ≤ (R t).w 1) (hr : ∀ t, 0 < (R t).w 0)
    (hpair : ∀ t, Stable (panel (X t) (Y t) c) (R t) (R t))
    (hq : ∀ t, Endpoint q (R t) (X t)) (hs : Balanced s d q) :
    Balanced ((grid (fun _ : L => Bit)).prod s) (times c d) (paired p q) := by
  apply of_order (fun l => Bridge.key Fin.val (q l))
  intro M hM
  apply carries_iff.mpr
  intro z b hb
  simp only [paired,Law.prod_mean]
  refine flow_mean w X Y R hd hne _ ?_
  intro t
  have hh := edge (hne t) (hpair t) (hq t).1 (hq t).2 (hord t) (hr t) hs hM hb
  simpa only [Law.prod_mean] using hh

#print axioms flow_mean
#print axioms flow
end
end SmithMixed.Flag.Joint.Inside
