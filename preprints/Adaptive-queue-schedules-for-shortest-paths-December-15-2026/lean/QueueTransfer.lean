import QueueSchedule
/-! An explicit directed graph and a simulation with delayed initial offers.
Each relay issues one offer then advances to the previous position. -/
namespace QueueChain
open Finset
variable {r h K : ℕ}

abbrev Column (h : ℕ) := Fin (2*h+1)
abbrev Node (r h : ℕ) := Option (Fin r × Column h × Bool)
def relay (i : Fin r) (j : Column h) : Node r h := some (i,j,false)
def cell (i : Fin r) (j : Column h) : Node r h := some (i,j,true)
def depth (h j : ℕ) := 2*h+1-j

def metric (π : Family r h) : Node r h → ℕ
  | none => 0
  | some (i,j,a) => if a then weight π i j.val else depth h j.val

inductive Arc (π : Family r h) : Node r h → Node r h → ℕ → Prop
  | beginAt (i) : Arc π none (relay i (Fin.last (2*h))) 1
  | chain (i) (j k : Column h) (e : k.val = j.val+1) :
      Arc π (relay i k) (relay i j) 1
  | issue (i) (j : Column h) :
      Arc π (relay i j) (cell i j) (weight π i j.val + j.val - depth h j.val)
  | send (i) (j k : Column h) (e : k.val = j.val+1) :
      Arc π (cell i j) (cell i k) (weight π i k.val - weight π i j.val)
  | back (i) : Arc π (cell i (Fin.last (2*h))) none 1

inductive Walk (π : Family r h) : Node r h → ℕ → Prop
  | root : Walk π none 0
  | step {u v d w} : Walk π u d → Arc π u v w → Walk π v (d+w)

theorem large (π : Family r h) (i : Fin r) (j : ℕ) : 2*h+1 < weight π i j := by
  have b : 2 ≤ (2*h+2)*(r+1) := by nlinarith
  unfold weight
  have pp := Nat.mul_le_mul_left (2*h+1) (show 2 ≤ (2*h+2)*(r+1) + j*(r+1) + (pos π i j).val by omega)
  omega

theorem rises (π : Family r h) (i : Fin r) {j l : ℕ} (hj : j ≤ 2*h) (lt : j < l) :
    weight π i j + j < weight π i l := by
  have a : (pos π i j).val < r := (pos π i j).isLt
  have b := Nat.mul_le_mul_right (r+1) lt
  rw [Nat.succ_mul] at b
  have c : (2*h+2)*(r+1)+j*(r+1)+(pos π i j).val + 1 ≤
      (2*h+2)*(r+1)+l*(r+1)+(pos π i l).val := by omega
  have bound := Nat.mul_le_mul_left (2*h+1) c
  rw [Nat.mul_add (2*h+1) (_ + _) 1, Nat.mul_one] at bound
  unfold weight
  omega

theorem arc_bound {π : Family r h} {u v : Node r h} {w : ℕ} (e : Arc π u v w) :
    0 < w ∧ metric π v ≤ metric π u + w := by
  cases e with
  | beginAt => simp [metric,relay,depth]
  | back => simp [metric]
  | chain i j k eq =>
    simp [metric,relay,depth]
    omega
  | issue i j =>
    have := large π i j.val
    simp [metric,relay,cell,depth]
    omega
  | send i j k eq =>
    have := rises π i (j := j.val) (l := k.val) (by omega) (by omega)
    simp [metric,cell]
    omega

theorem relay_walk (π : Family r h) (i : Fin r) (j : Column h) :
    Walk π (relay i j) (depth h j.val) := by
  by_cases last : j.val = 2*h
  · have eq : j = Fin.last (2*h) := Fin.ext last
    rw [eq,show depth h (Fin.last (2*h)).val = 0+1 by simp [depth]]
    exact .step .root (.beginAt i)
  · let k : Column h := ⟨j.val+1,by omega⟩
    have e : k.val = j.val+1 := rfl
    rw [show depth h j.val = depth h k.val + 1 by unfold depth; omega]
    exact .step (relay_walk π i k) (.chain i j k e)
termination_by 2*h-j.val
decreasing_by omega

theorem cell_walk (π : Family r h) (i : Fin r) (j : Column h) :
    Walk π (cell i j) (weight π i j.val) := by
  by_cases zero : j.val = 0
  · have e := Walk.step (relay_walk π i j) (Arc.issue i j)
    have hi := large π i j.val
    rwa [show depth h j.val + (weight π i j.val + j.val - depth h j.val) =
      weight π i j.val by unfold depth; omega] at e
  · let k : Column h := ⟨j.val-1,by omega⟩
    have eq : j.val = k.val+1 := by simp [k]; omega
    have e := Walk.step (cell_walk π i k) (Arc.send i k j eq)
    have hi := rises π i (j := k.val) (l := j.val) (by omega) (by omega)
    rwa [show weight π i k.val + (weight π i j.val - weight π i k.val) =
      weight π i j.val by omega] at e
termination_by j.val
decreasing_by omega

theorem exact_metric (π : Family r h) (u : Node r h) :
    Walk π u (metric π u) ∧ ∀ d, Walk π u d → metric π u ≤ d := by
  constructor
  · rcases u with _|⟨i,j,a⟩
    · exact .root
    cases a
    · exact relay_walk π i j
    · exact cell_walk π i j
  · intro d walk
    induction walk with
    | root => exact le_rfl
    | step _ e ih => exact (arc_bound e).2.trans (Nat.add_le_add_right ih _)

theorem update {π : Family r h} {s : World r} {i : Fin r} {j : ℕ}
    (legal : Legal (2*h) (s i)) (mem : j ∈ (s i).q) (lt : j < 2*h) :
    let offer := label π s i j + (weight π i (j+1) - weight π i j)
    offer < label π s i (j+1) ∧ label π (advance h s (i,j)) i (j+1) = offer := by
  have e := (legal.active _ lt).mp mem
  have inc := rises π i (j := j) (l := j+1) lt.le (by omega)
  simp [advance,label,scan]
  omega

theorem count_nodes (r h : ℕ) :
    Fintype.card (Node r h) = 1+2*r*(2*h+1) := by
  simp [Node,Column]; ring

/-- The gate for i counts its as-yet-unissued initial offers. While it is
positive, its next relay is pending. A cell is visible from its issue on. -/
abbrev Gate (r : ℕ) := Fin r → ℕ
abbrev Event (r : ℕ) := Fin r × Option ℕ
abbrev Script (r : ℕ) := List (Event r)

def openNext (g : Gate r) (i : Fin r) : Gate r :=
  fun a => if i=a then g i - 1 else g a

def strip : Script r → Plan r
  | [] => []
  | (_,none)::xs => strip xs
  | (i,some j)::xs => (i,j)::strip xs

def price (π : Family r h) (g : Gate r) (s : World r) (i : Fin r) :=
  if g i = 0 then label π s i (s i).k else depth h (g i - 1)

def visible (g : Gate r) (s : World r) (i : Fin r) (j : ℕ) :=
  g i ≤ j ∧ j ∈ (s i).q

def earlier (π : Family r h) (g : Gate r) (s : World r) (z : Job r) :=
  univ.filter (fun a => (0 < g a ∨ (s a).k ≤ 2*h) ∧
    price π g s a < label π s z.1 z.2)

theorem covered (π : Family r h) (s : World r) (g : Gate r) (z : Job r) :
    cheaper π s z ⊆ earlier π g s z := by
  intro i hi
  obtain ⟨le,lt⟩ := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,Or.inr le,?_⟩
  unfold price
  split
  · exact lt
  · have := large π i (s i).k
    apply lt_of_le_of_lt _ lt
    unfold depth label
    omega

def over (π : Family r h) (K : ℕ) (g : Gate r) (s : World r) (i : Fin r) (j : ℕ) :=
  if g i ≤ j+1 ∧ j+1 ∈ (s i).q ∧ K ≤ (earlier π g s (i,j)).card then 1 else 0

def fee (π : Family r h) (K : ℕ) (g : Gate r) (s : World r) : Script r → ℕ
  | [] => 0
  | (i,none)::xs => fee π K (openNext g i) s xs
  | (i,some j)::xs => pay (2*h) j + h * over π K g s i j +
      fee π K g (advance h s (i,j)) xs

def executes (h : ℕ) (g : Gate r) (s : World r) : Script r → Prop
  | [] => ∀ i, g i = 0 ∧ (s i).gap (2*h) = 0
  | (i,none)::xs => 0 < g i ∧ executes h (openNext g i) s xs
  | (i,some j)::xs => visible g s i j ∧ executes h g (advance h s (i,j)) xs

theorem strip_ok (π : Family r h) (K : ℕ) {g : Gate r} {s : World r} {xs : Script r}
    (ok : executes h g s xs) :
    completes h s (strip xs) ∧
      work h (strip xs) + h * jumps π K s (strip xs) ≤ fee π K g s xs := by
  induction xs generalizing s g with
  | nil => exact ⟨fun i => (ok i).2,by simp [strip,work,jumps,fee]⟩
  | cons z zs ih =>
    rcases z with ⟨i,_|j⟩
    · exact ih ok.2
    · obtain ⟨⟨ready,hj⟩,ok⟩ := ok
      obtain ⟨correct,cost⟩ := ih ok
      refine ⟨⟨hj,correct⟩,?_⟩
      have jump : escape π K s (i,j) ≤ over π K g s i j := by
        unfold escape over
        split
        · next h0 =>
          rw [ite_eq_left ⟨by omega,h0.1,h0.2.trans (card_le_card (covered π s g (i,j)))⟩]
        · omega
      have := Nat.mul_le_mul_left h jump
      simp only [strip,work,jumps,fee,Nat.mul_add]
      omega

def timely (π : Family r h) (K W : ℕ) (xs : Script r) :=
  let g : Gate r := fun _ => 2*h+1
  let s : World r := fun _ => start (2*h)
  executes h g s xs ∧ fee π K g s xs ≤ W

theorem gives_success {π : Family r h} {W : ℕ} {xs : Script r} (ok : timely π K W xs) :
    success π K W (strip xs) :=
  let e := strip_ok π K ok.1
  ⟨e.2.trans ok.2,e.1⟩

#print axioms count_nodes
#print axioms arc_bound
#print axioms exact_metric
#print axioms update
#print axioms strip_ok
#print axioms gives_success
end QueueChain
