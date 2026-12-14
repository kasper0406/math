import SmithOverlapTree
import SmithUniformExample

/-! The three-arm star for testing sharpness over imperfect residue
fields. A passive binary label at the center is repeated. -/
namespace SmithGauge.InseparableStar
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section

abbrev L := Fin 3
abbrev V := Option L

def own (i : Half L) : V := if i.2 then some i.1 else none
abbrev dim (_ : L) := 2
abbrev phys (_ : V) := D
def side (e : L) (x : V) := decide (x ≠ some e)

theorem sep (e : L) : Separates own e (side e) := by
  refine ⟨by simp [own,side],by simp [own,side],fun f h => ?_⟩
  simp [own,side,h]

theorem tree : TreeIncidence own := by
  refine ⟨⟨none⟩,?_,fun e => ⟨side e,sep e⟩⟩
  intro f hf x y
  have he (z) : f z = f none := by
    cases z with
    | none => rfl
    | some e => exact (hf e).symm
  exact (he x).trans (he y).symm

def middle : L ≃ Ends own none where
  toFun e := ⟨(e,false),rfl⟩
  invFun x := x.val.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨i,b⟩,hb⟩
    cases b
    · rfl
    simp [own] at hb

def tip (e : L) : Ends own (some e) := ⟨(e,true),rfl⟩

theorem tip_eq {e : L} (x : Ends own (some e)) : x = tip e := by
  rcases x with ⟨⟨i,b⟩,hb⟩
  cases b <;> simp [own] at hb
  subst i; rfl

variable {R : Type} [CommRing R]

def amps (s : R) (e : Fin 4) := if e.val = 3 then s else 1

def loc (e : Fin 4) (i : Ends own none) : D := form.ix (middle.symm i) e

def center (s : R) (x : Ends own none → D) :=
  ∑ e, if loc e = x then amps s e else 0

def tables (s : R) : Tables R own dim phys
  | none => fun x => center s x.2
  | some e => fun x => if x.1 = x.2 (tip e) then 1 else 0

def funVal (s : R) (x : V → D) :=
  ∑ e, if (fun l => form.ix l e) = (fun l => x (some l)) then amps s e else 0

theorem center_val (s : R) (x : V → D) :
    center s (fun i => x (some (middle.symm i))) = funVal s x := by
  refine sum_congr rfl fun e _ => ?_
  have h : loc e = (fun i => x (some (middle.symm i))) ↔
      (fun l => form.ix l e) = (fun l => x (some l)) := by
    constructor
    · exact fun h => funext fun l => congrFun h (middle l)
    exact fun h => funext fun i => congrFun h (middle.symm i)
  simp only [h]

def direct (s : R) (a b c : D) : R :=
  (if a = 1 ∧ b = 0 ∧ c = 0 then 1 else 0) +
  (if a = 0 ∧ b = 1 ∧ c = 0 then 1 else 0) +
  (if a = 0 ∧ b = 0 ∧ c = 1 then 1 else 0) +
  (if a = 1 ∧ b = 1 ∧ c = 1 then s else 0)

theorem explicit (s : R) (x : V → D) :
    funVal s x = direct s (x (some 0)) (x (some 1)) (x (some 2)) := by
  simp [funVal,funext_iff,Fin.forall_fin_succ,Fin.sum_univ_succ,form,amps,direct,
    eq_comm (a := (0 : D)),eq_comm (a := (1 : D)),add_assoc]

#print axioms explicit
end
end SmithGauge.InseparableStar
