import GrowthRouteRank
import GrowthRouteFourier

/-! A constant-sum code provides tests in both orientations. -/
namespace GrowthRoute.Digits
open Finset
noncomputable section

variable {q d b : ℕ} [NeZero d]

abbrev radix (q d : ℕ) := (q+1)*d

omit [NeZero d] in
theorem total_le (x : Free q d) : (∑ i, (x i).val) ≤ q*d := by
  simpa using sum_le_card_nsmul univ _ d (fun i _ => (x i).isLt.le)

theorem fits (q d : ℕ) : d ≤ radix q d := by
  unfold radix
  rw [Nat.add_mul]
  omega

def encode (x : Free q d) : Code q (radix q d) :=
  Fin.cons (α := fun _ => Fin (radix q d))
    ⟨q*d - ∑ i, (x i).val,by
      have := NeZero.pos d
      unfold radix
      rw [Nat.add_mul]
      omega⟩
    (fun i => ⟨(x i).val,lt_of_lt_of_le (x i).isLt (fits q d)⟩)

theorem encode_sum (x : Free q d) : ∑ l, (encode x l).val = q*d := by
  rw [Fin.sum_univ_succ]
  simpa [encode] using Nat.sub_add_cancel (total_le x)

theorem encode_inj : Function.Injective (encode (q:=q) (d:=d)) := by
  intro x y he
  funext l
  apply Fin.ext
  simpa [encode] using congrArg (fun z : Code q (radix q d) => (z l.succ).val) he

def mask (c : Coord q) (x : Free q d) : Finset (Free q d) :=
  univ.filter fun y => encode y ∈ tag c (encode x)

theorem mask_directed : Directed (mask (q:=q) (d:=d)) := by
  intro x y he
  by_contra! h
  have hh (c : Coord q) : (encode x c).val ≤ (encode y c).val := by
    simpa [mask,tag] using h c
  have hne : encode x ≠ encode y := fun heq => he (encode_inj heq)
  obtain ⟨c,hc⟩ := Function.ne_iff.mp hne
  have hlt : ∑ i, (encode x i).val < ∑ i, (encode y i).val :=
    sum_lt_sum (fun i _ => hh i) ⟨c,mem_univ _, lt_of_le_of_ne (hh c)
      (fun heq => hc (Fin.ext heq))⟩
  rw [encode_sum,encode_sum] at hlt
  exact lt_irrefl _ hlt

abbrev Choice (q d : ℕ) := Free q (radix q d)

variable [NeZero b]

def signedProbe (hb : 100*((q:ℤ)+1)*(radix q d) ≤ b) :
    Probe (mask (q:=q) (d:=d)) (Choice q d) (Choice q d × Choice q d)
      (Word q b) (Word q b) where
  label := label
  point := fun c a x u => point c a (encode x) (encode u.1,u.2)
  label_inj := label_inj hb
  point_inj := by
    intro c a x u hu v hv he
    have hh := point_inj hb c a (encode x) (x₁ := (encode u.1,u.2))
      (show encode u.1 ∈ tag c (encode x) from (mem_filter.mp hu).2)
      (x₂ := (encode v.1,v.2))
      (show encode v.1 ∈ tag c (encode x) from (mem_filter.mp hv).2) he
    have hh' := Prod.mk.inj hh
    exact Prod.ext (encode_inj hh'.1) hh'.2

#print axioms signedProbe
#print axioms mask_directed
end
end GrowthRoute.Digits
