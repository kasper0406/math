import GrowthRouteCharge
import GrowthRouteMatch

/-! Disjoint matching probes for the original Fourier map. The first
index records the difference word. The other two range over a matching. -/
namespace GrowthRoute.Mixed
open Matrix Finset GrowthShared
open GrowthRoute.Digits (Coord Free radix encode encode_inj digit read_digit filler filler_sq rot rot_apply rot_le)
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {q d b : ℕ} [NeZero d] [NeZero b]

abbrev Label (q b : ℕ) := Direct.W (q+1+4) (4*b)

def root (c : Coord q) (a x y : Free q d) (i : Fin 4) : ℤ :=
  (filler (b:=b) (-charge c a x y) i).val

def lab (c : Coord q) (a : Free q d) : Label q b :=
  Fin.append (fun l => digit _ (base c a l)) (fun _ => 0)

def jword (c : Coord q) (a x y : Free q d) : Label q b :=
  Fin.append (fun l => digit _ (base c a l + v x y l))
    (fun i => digit _ (root (b:=b) c a x y i))

def kw (u : Free q d) (l : Coord q) : ℤ := (radix q d : ℤ) + (encode u l).val

def iword (_c : Coord q) (_a x y u : Free q d) : Label q b :=
  Fin.append (fun l => digit _ (kw u l - v x y l)) (fun _ => 0)

def kword (c : Coord q) (a x y u : Free q d) : Label q b :=
  Fin.append (fun l => digit _ (kw u l)) (fun i => digit _ (2 * root (b:=b) c a x y i))

variable (hb : 100*((q:ℤ)+1)^2 * radix q d ≤ b)

omit [NeZero d] [NeZero b] in
theorem basic (hb : 100*((q:ℤ)+1)^2 * radix q d ≤ b) :
    100 * (radix q d : ℤ) ≤ b := by
  have ht : 1 ≤ ((q:ℤ)+1)^2 := by nlinarith [Int.natCast_nonneg q]
  nlinarith [mul_le_mul_of_nonneg_right ht (Int.natCast_nonneg (radix q d))]

omit [NeZero d] [NeZero b] in
theorem base_range (hb : 100*((q:ℤ)+1)^2 * radix q d ≤ b)
    (c : Coord q) (a : Free q d) (l : Coord q) :
    2*(radix q d : ℤ) ≤ base c a l ∧ base c a l ≤ b := by
  by_cases he : l = c
  · rw [base,ite_eq_left he]
    have ht : 1 ≤ ((q:ℤ)+1)^2 := by nlinarith [Int.natCast_nonneg q]
    constructor <;> nlinarith [Int.natCast_nonneg (radix q d),
      mul_le_mul_of_nonneg_right ht (Int.natCast_nonneg (radix q d))]
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq he
  rw [base,ite_eq_right he,Digits.side]
  have hi := Digits.fits q d
  have := basic hb
  omega

omit [NeZero d] in
include hb in
theorem lab_read (c : Coord q) (a : Free q d) (l : Coord q) :
    (((lab (b:=b) c a) (l.castAdd 4)).val : ℤ) = base c a l := by
  rw [lab,Fin.append_left]
  have := base_range hb c a l
  have := NeZero.pos b
  exact read_digit _ (by omega)

include hb in
theorem j_read (c : Coord q) (a x y : Free q d) (l : Coord q) :
    (((jword (b:=b) c a x y) (l.castAdd 4)).val : ℤ) = base c a l + v x y l := by
  rw [jword,Fin.append_left]
  have := base_range hb c a l
  have := basic hb
  unfold v
  exact read_digit _ (by omega)

include hb in
theorem i_read (c : Coord q) (a x y u : Free q d) (l : Coord q) :
    (((iword (b:=b) c a x y u) (l.castAdd 4)).val : ℤ) = kw u l - v x y l := by
  rw [iword,Fin.append_left]
  have := basic hb
  unfold kw v
  exact read_digit _ (by omega)

include hb in
theorem k_read (c : Coord q) (a x y u : Free q d) (l : Coord q) :
    (((kword (b:=b) c a x y u) (l.castAdd 4)).val : ℤ) = kw u l := by
  rw [kword,Fin.append_left]
  have := basic hb
  unfold kw
  exact read_digit _ (by omega)

def fullMask (c : Coord q) (x : Free q d) : Finset (Free q d) :=
  insert x (mask c x)

theorem covered (x y : Free q d) : ∃ c, y ∈ fullMask c x := by
  by_cases h : x = y
  · exact ⟨0,by simp [fullMask,h]⟩
  obtain ⟨c,hc⟩ := mask_directed x y h
  exact ⟨c,mem_insert_of_mem hc⟩

def probe (hb : 100*((q:ℤ)+1)^2 * radix q d ≤ b) :
    Match (fullMask (q:=q) (d:=d)) (Free q d) (Free q d) (Label q b) (Label q b) where
  label := lab
  first := jword
  second := iword
  third := kword
  label_inj := by
    intro c a a' he
    funext i
    have hh := congrArg (fun z : Label q b => ((z ((c.succAbove i).castAdd 4)).val : ℤ)) he
    simp only [lab_read hb,base,c.succAbove_ne,↓reduceIte,Digits.side] at hh
    exact Fin.ext (by omega)
  first_inj := by
    intro c a x y y' he
    apply encode_inj
    funext l
    have hh := congrArg (fun z : Label q b => ((z (l.castAdd 4)).val : ℤ)) he
    simp only [j_read hb,v] at hh
    exact Fin.ext (by omega)
  second_inj := by
    intro c a x y u u' he
    apply encode_inj
    funext l
    have hh := congrArg (fun z : Label q b => ((z (l.castAdd 4)).val : ℤ)) he
    simp only [i_read hb,kw] at hh
    exact Fin.ext (by omega)
  third_inj := by
    intro c a x y u u' he
    apply encode_inj
    funext l
    have hh := congrArg (fun z : Label q b => ((z (l.castAdd 4)).val : ℤ)) he
    simp only [k_read hb,kw] at hh
    exact Fin.ext (by omega)

end
end GrowthRoute.Mixed
