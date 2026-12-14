import GrowthRouteDigits

namespace GrowthRoute.Digits
open Finset
noncomputable section

abbrev Point (q b : ℕ) := Word q b × Word q b × Word q b
variable {q d b : ℕ} [NeZero b]

/-- The two modular frequencies and total interpolation exponent. -/
def freq (h : Word q b) (p : Point q b) (l : Coord q) : ℤ :=
  (p.1.1 l).val - (h.1 l).val + (p.2.1.1 l).val - (p.2.2.1 l).val

def aux (h : Word q b) (p : Point q b) (l : Fin 4) : ℤ :=
  (p.1.2 l).val - (h.2 l).val + (p.2.1.2 l).val - (p.2.2.2 l).val

def degree (h : Word q b) (p : Point q b) : ℤ :=
  (∑ l, (((p.1.1 l).val - (h.1 l).val : ℤ)^2 + 2*(h.1 l).val * freq h p l)) +
    (∑ l, (((p.1.2 l).val - (h.2 l).val : ℤ)^2 + 2*(h.2 l).val * aux h p l))

def label (c : Coord q) (a : Free q d) : Word q b :=
  (fun l => digit b (slot c (b-1:ℤ) 0 a l), fun _ => 0)

def point (c : Coord q) (a : Free q d) (x : Code q d)
    (u : Code q d × Free q d × Free q d) : Point q b :=
  let j := slot c 0 0 u.2.1
  let k := slot c (b-1:ℤ) (4*d) u.2.2
  let h := slot c (b-1:ℤ) 0 a
  let i := fun l => k l + h l - j l + offset b c x u.1 l
  let f := filler (b:=b) (-(∑ l, charge b c a u.2.1 x u.1 l))
  ((fun l => digit _ (j l), f), (fun l => digit _ (i l),fun _ => 0), (fun l => digit _ (k l), f))

theorem slot_read (hb : 100*((q:ℤ)+1)*d ≤ b) (c : Coord q) (m e : ℤ)
    (hm : 0 ≤ m ∧ m < b) (he : 0 ≤ e ∧ e ≤ 4*d) (a : Free q d) (l : Coord q) :
    ((digit b (slot c m e a l)).val : ℤ) = slot c m e a l := by
  apply read_digit
  have hb' := scale hb
  induction l using Fin.succAboveCases c with
  | _ => simp only [center,side]; omega

theorem label_read (hb : 100*((q:ℤ)+1)*d ≤ b) (c : Coord q) (a : Free q d)
    (l : Coord q) : (((label (b:=b) c a).1 l).val : ℤ) = slot c (b-1:ℤ) 0 a l :=
  slot_read hb _ _ _ (by have := NeZero.pos b; omega) (by omega) _ _

theorem label_inj (hb : 100*((q:ℤ)+1)*d ≤ b) (c : Coord q) :
    Function.Injective (label (b:=b) (d:=d) c) := by
  intro a a' h
  funext l
  have he := congrArg (fun w : Word q b => ((w.1 (c.succAbove l)).val : ℤ)) h
  apply Fin.ext
  simpa [label_read hb,side] using he

theorem read_j (hb : 100*((q:ℤ)+1)*d ≤ b) (c : Coord q) (a : Free q d) (x : Code q d)
    (u : Code q d × Free q d × Free q d) (l : Coord q) :
    (((point (b:=b) c a x u).1.1 l).val : ℤ) = slot c 0 0 u.2.1 l :=
  slot_read hb _ _ _ (by have := NeZero.pos b; omega) (by omega) _ _

theorem read_k (hb : 100*((q:ℤ)+1)*d ≤ b) (c : Coord q) (a : Free q d) (x : Code q d)
    (u : Code q d × Free q d × Free q d) (l : Coord q) :
    (((point (b:=b) c a x u).2.2.1 l).val : ℤ) = slot c (b-1:ℤ) (4*d) u.2.2 l :=
  slot_read hb _ _ _ (by have := NeZero.pos b; omega) (by omega) _ _

theorem freq_point (hb : 100*((q:ℤ)+1)*d ≤ b) (c : Coord q) (a : Free q d) (x : Code q d)
    (u : Code q d × Free q d × Free q d) (hu : u.1 ∈ tag c x) (l : Coord q) :
    freq (label (b:=b) c a) (point c a x u) l = offset b c x u.1 l := by
  unfold freq
  rw [label_read hb, read_j hb,read_k hb]
  let i := slot c (b-1:ℤ) (4*d) u.2.2 l + slot c (b-1:ℤ) 0 a l -
    slot c 0 0 u.2.1 l + offset b c x u.1 l
  have hi : 0 ≤ i ∧ i < b := by
    have hh := scale hb
    have h' : (u.1 c).val < (x c).val := (mem_filter.mp hu).2
    unfold i
    induction l using Fin.succAboveCases c with
    | _ => simp only [center,side,offset,Fin.succAbove_ne, ↓reduceIte]; omega
  have he : (((point (b:=b) c a x u).2.1.1 l).val : ℤ) = i := read_digit i hi
  rw [he]
  unfold i
  ring

theorem aux_point (c : Coord q) (a : Free q d) (x : Code q d)
    (u : Code q d × Free q d × Free q d) (l : Fin 4) :
    aux (label (b:=b) c a) (point c a x u) l = 0 := by
  simp [aux,label,point]

theorem degree_point [NeZero d] (hb : 100*((q:ℤ)+1)*d ≤ b) (c : Coord q)
    (a : Free q d) (x : Code q d) (u : Code q d × Free q d × Free q d)
    (hu : u.1 ∈ tag c x) :
    degree (label (b:=b) c a) (point c a x u) = 0 := by
  simp only [degree,read_j hb,label_read hb,freq_point hb c a x u hu, aux_point,
    mul_zero,add_zero]
  let s := ∑ l, charge b c a u.2.1 x u.1 l
  have he := filler_sq _ (charge_bound hb c a u.2.1 x u.1)
  change s + (∑ l, (((filler (b:=b) (-s) l).val : ℤ) - (0 : Fin (2*b)).val)^2) = 0
  simpa [s] using congrArg (fun z : ℤ => s + z) he

theorem point_inj (hb : 100*((q:ℤ)+1)*d ≤ b) (c : Coord q) (a : Free q d) (x : Code q d) :
    Set.InjOn (point (b:=b) c a x) {u | u.1 ∈ tag c x} := by
  intro u hu v hv h
  apply Prod.ext
  · funext l
    have he := congrArg (fun p => freq (label (b:=b) c a) p l) h
    simp only [freq_point hb c a x u hu,freq_point hb c a x v hv,offset] at he
    exact Fin.ext (by omega)
  apply Prod.ext
  · funext l
    have he := congrArg (fun p : Point q b => ((p.1.1 (c.succAbove l)).val : ℤ)) h
    apply Fin.ext
    simpa [read_j hb,side] using he
  · funext l
    have he := congrArg (fun p : Point q b => ((p.2.2.1 (c.succAbove l)).val : ℤ)) h
    apply Fin.ext
    simpa [read_k hb,side] using he

def probe (hb : 100*((q:ℤ)+1)*d ≤ b) :
    Probe (tag (q:=q) (d:=d)) (Free q d) (Free q d × Free q d) (Word q b) (Word q b) :=
  ⟨label,point,label_inj hb, point_inj hb⟩

#print axioms probe
#print axioms degree_point
end
end GrowthRoute.Digits
