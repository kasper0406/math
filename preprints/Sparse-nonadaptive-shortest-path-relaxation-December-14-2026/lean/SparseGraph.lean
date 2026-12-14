import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite construction by conditional expectations. No probability axioms. -/
namespace SparseGraph
noncomputable section
open Finset Real
open scoped Classical
variable {V : Type} [Fintype V] {n d b s : ℕ}

def z (n d s : ℕ) : ℝ := n / (4 * (d : ℝ) * s)
def t (d : ℕ) : ℝ := 1 + (d : ℝ)⁻¹
def Small (n d b : ℕ) := 64 * exp 1 ^ 2 * (d : ℝ)^2 * b ≤ n

theorem initial_size (hn : 0 < n) (hd : 0 < d) (hs : 0 < s) (cap : Small n d s) :
    (n.choose s : ℝ) * (t d ^ (d*s) / z n d s ^ (2*s)) ≤ (1/4:ℝ)^s := by
  have ch : (n.choose s : ℝ) ≤ ((n : ℝ) / s * exp 1)^s := by
    refine le_trans (Nat.choose_le_pow_div s n) ?_
    have e := Real.pow_div_factorial_le_exp (s : ℝ) (by positivity) s
    rw [← mul_one (s : ℝ),Real.exp_nat_mul,mul_one] at e
    rw [mul_pow]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left e
      (show 0 ≤ ((n : ℝ)/s)^s by positivity))
    rw [div_pow]
    field_simp
  have tp : t d ^ (d*s) ≤ (exp 1)^s := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) Real.one_add_inv_pow_le_exp s
  have qp : 0 < z n d s := by unfold z; positivity
  have lim : ((n : ℝ) / s * exp 1) * (exp 1 / z n d s ^ 2) ≤ 1/4 := by
    unfold z
    unfold Small at cap
    field_simp
    linarith only [cap]
  rw [pow_mul (z n d s)]
  refine le_trans (mul_le_mul ch (div_le_div_of_nonneg_right tp (by positivity))
    (by unfold t; positivity) (by positivity)) ?_
  rw [← div_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) lim s

theorem sub_small (cap : Small n d b) (le : s ≤ b) : Small n d s :=
  le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by positivity)) cap

theorem z_large (hd : 0 < d) (hs : 0 < s) (cap : Small n d s) : 1 ≤ z n d s := by
  unfold z
  rw [le_div_iff₀ (by positivity)]
  have he : 1 ≤ exp 1 := Real.one_le_exp (by norm_num)
  have he2 : 1 ≤ exp 1 ^ 2 := one_le_pow₀ he
  have dd : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine le_trans ?_ cap
  rw [one_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have aux : (d : ℝ) ≤ d ^ 2 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right he2 (sq_nonneg (d:ℝ)),aux,dd]

abbrev Arcs (V : Type) := Finset (V × V)
def hits (g : Arcs V) (S : Finset V) :=
  (g.filter fun e => e.1 ∈ S ∧ e.2 ∈ S).card
def used (g : Arcs V) (S : Finset V) := (g.filter fun e => e.1 ∈ S).card

def term (n d : ℕ) (g : Arcs V) (S : Finset V) : ℝ :=
  (t d ^ (d*S.card) / z n d S.card ^ (2*S.card)) *
    z n d S.card ^ hits g S / t d ^ used g S

def total (n d b : ℕ) (g : Arcs V) : ℝ :=
  ∑ i ∈ range b, ∑ S ∈ (univ : Finset V).powersetCard (i+1), term n d g S

theorem start (size : Fintype.card V = n) (hn : 0 < n) (hd : 0 < d) (cap : Small n d b) :
    total n d b (∅ : Arcs V) < 1 := by
  have lim : ∑ i ∈ range b, (1/4:ℝ)^(i+1) < 1 := by
    simp_rw [pow_succ]
    rw [← sum_mul]
    linarith only [geom_sum_mul (1/4:ℝ) b,show 0 < (1/4:ℝ)^b by positivity]
  refine lt_of_le_of_lt (sum_le_sum ?_) lim
  intro i hi
  have small := sub_small cap (show i+1 ≤ b from mem_range.mp hi)
  refine le_trans (le_of_eq ?_) (initial_size hn hd (Nat.succ_pos i) small)
  let f := t d ^ (d*(i+1)) / z n d (i+1) ^ (2*(i+1))
  have eq : ∀ S ∈ (univ : Finset V).powersetCard (i+1),
      term n d ∅ S = f := by
    intro S h
    simp [term,hits,used,(mem_powersetCard.mp h).2,f]
  rw [sum_congr rfl eq,sum_const,card_powersetCard,card_univ,size,nsmul_eq_mul]

omit [Fintype V] in
theorem term_nn (n d : ℕ) (g : Arcs V) (S : Finset V) : 0 ≤ term n d g S := by
  unfold term t z
  positivity

omit [Fintype V] in
theorem next_term (g : Arcs V) (S : Finset V) {x y : V} (fresh : (x,y) ∉ g)
    (hx : x ∈ S) :
    term n d (insert (x,y) g) S * t d =
      term n d g S * (if y ∈ S then z n d S.card else 1) := by
  have hp : 0 < t d := by unfold t; positivity
  have u : used (insert (x,y) g) S = used g S + 1 := by
    unfold used
    rw [filter_insert,ite_eq_left hx,card_insert_of_notMem
      (fun h => fresh (mem_filter.mp h).1)]
  unfold term
  rw [u,pow_succ]
  all_goals
    by_cases hy : y ∈ S
    · have h : hits (insert (x,y) g) S = hits g S + 1 := by
        unfold hits
        rw [filter_insert,ite_eq_left (And.intro hx hy),card_insert_of_notMem
          (fun h => fresh (mem_filter.mp h).1)]
      rw [h,pow_succ,ite_eq_left hy]
      field_simp
    · have h : hits (insert (x,y) g) S = hits g S := by
        simp [hits,filter_insert,hy]
      rw [h,ite_eq_right hy]
      field_simp

omit [Fintype V] in
theorem avg (g : Arcs V) (S T : Finset V) (x : V)
    (fresh : ∀ y ∈ T, (x,y) ∉ g) (room : n ≤ 4*T.card) (hd : 0 < d) :
    ∑ y ∈ T, term n d (insert (x,y) g) S ≤ ∑ _y ∈ T, term n d g S := by
  by_cases hx : x ∈ S
  · have hp : 0 < t d := by unfold t; positivity
    have hs : 0 < S.card := card_pos.mpr ⟨x,hx⟩
    have hz : 0 ≤ z n d S.card := by unfold z; positivity
    apply le_of_mul_le_mul_right _ hp
    rw [sum_mul,sum_mul]
    have price (y : V) (hy : y ∈ T) :
        term n d (insert (x,y) g) S * t d ≤
        term n d g S * (1 + z n d S.card * (if y ∈ S then 1 else 0)) := by
      rw [next_term g S (fresh y hy) hx]
      apply mul_le_mul_of_nonneg_left _ (term_nn _ _ _ _)
      by_cases h : y ∈ S <;> simp [h]
    refine le_trans (sum_le_sum price) ?_
    rw [← mul_sum,sum_add_distrib,← mul_sum,sum_boole,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_left_comm (T.card : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (term_nn _ _ _ _)
    have sub : (T.filter fun y => y ∈ S).card ≤ S.card :=
      card_le_card (fun y hy => (mem_filter.mp hy).2)
    have a : z n d S.card * (S.card : ℝ) ≤ T.card * (d : ℝ)⁻¹ := by
      have u : (n : ℝ) ≤ 4 * (T.card : ℝ) := by exact_mod_cast room
      unfold z
      field_simp
      linarith
    have h := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr sub) hz).trans a
    unfold t
    linarith only [h]
  · exact le_of_eq (sum_congr rfl fun y _ => by simp [term,hits,used,filter_insert,hx])

theorem choose_head (g : Arcs V) (T : Finset V) (x : V)
    (fresh : ∀ y ∈ T, (x,y) ∉ g) (room : n ≤ 4*T.card) (hn : 0 < n) (hd : 0 < d)
    (b : ℕ) : ∃ y ∈ T, total n d b (insert (x,y) g) ≤ total n d b g := by
  refine exists_le_of_sum_le (card_pos.mp (by omega)) ?_
  unfold total
  rw [sum_comm (s := T),sum_comm (s := T)]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm (s := T),sum_comm (s := T)]
  exact sum_le_sum (fun S _ => avg g S T x fresh room hd)

def side (g : Arcs V) (f : V × V → V) (v : V) := (g.filter fun e => f e = v).card

theorem side_sum (g : Arcs V) (f : V × V → V) : ∑ v, side g f v = g.card := by
  simpa [side] using sum_fiberwise g f (fun _ => (1 : ℕ))

omit [Fintype V] in
theorem side_ins (g : Arcs V) (f : V × V → V) (new : V × V) (fresh : new ∉ g) (v : V) :
    side (insert new g) f v = side g f v + if f new = v then 1 else 0 := by
  unfold side
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => fresh (mem_filter.mp h).1)]
  · simp

theorem space (g : Arcs V) (size : Fintype.card V = n) (hd : 0 < d) (upper : 4*d ≤ n)
    (out : ∀ x, side g Prod.fst x ≤ d) (x : V) (low : side g Prod.fst x < d) :
    ∃ T : Finset V, n ≤ 4*T.card ∧
      ∀ y ∈ T, (x,y) ∉ g ∧ x ≠ y ∧ side g Prod.snd y < 2*d := by
  let full := (univ : Finset V).filter fun y => 2*d ≤ side g Prod.snd y
  let old := (g.filter fun e => e.1 = x).image Prod.snd
  have sm : 2*full.card ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [mul_assoc,mul_left_comm 2]
    calc
      _ = ∑ _y ∈ full, 2*d := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ y ∈ full, side g Prod.snd y := sum_le_sum (fun y h => (mem_filter.mp h).2)
      _ ≤ ∑ y, side g Prod.snd y := sum_le_sum_of_subset (subset_univ _)
      _ = ∑ z, side g Prod.fst z := by rw [side_sum,side_sum]
      _ ≤ ∑ _z : V, d := sum_le_sum (fun z _ => out z)
      _ = n*d := by rw [sum_const_nat (fun _ _ => rfl),card_univ,size]
  have small : old.card < d := lt_of_le_of_lt card_image_le low
  let skip := insert x (full ∪ old)
  refine ⟨univ \ skip,?_,?_⟩
  · have eq := card_sdiff_add_card_inter univ skip
    rw [univ_inter,card_univ,size] at eq
    have le : skip.card ≤ full.card + old.card + 1 :=
      (card_insert_le x _).trans (Nat.add_le_add_right (card_union_le _ _) 1)
    omega
  intro y hy
  have no := (mem_sdiff.mp hy).2
  simp only [skip,mem_insert,mem_union,not_or] at no
  refine ⟨fun h => no.2.2 (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨h,rfl⟩,rfl⟩),
    Ne.symm no.1,lt_of_not_ge ?_⟩
  exact fun h => no.2.1 (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem fill (size : Fintype.card V = n) (hd : 0 < d) (upper : 4*d ≤ n)
    (small : Small n d b) :
    ∃ g : Arcs V, (∀ x, (x,x) ∉ g) ∧ (∀ x, side g Prod.fst x = d) ∧
      (∀ y, side g Prod.snd y ≤ 2*d) ∧ total n d b g < 1 := by
  have hn : 0 < n := by omega
  suffices run : ∀ fuel : ℕ, ∀ g : Arcs V, n*d ≤ g.card + fuel →
      (∀ x, (x,x) ∉ g) → (∀ x, side g Prod.fst x ≤ d) →
      (∀ y, side g Prod.snd y ≤ 2*d) → total n d b g < 1 →
      ∃ G : Arcs V, (∀ x, (x,x) ∉ G) ∧ (∀ x, side G Prod.fst x = d) ∧
      (∀ y, side G Prod.snd y ≤ 2*d) ∧ total n d b G < 1 by
    exact run (n*d) ∅ (by simp) (by simp) (by simp [side]) (by simp [side])
      (start size hn hd small)
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro g limit loops out inc pot
    by_cases done : ∀ x, side g Prod.fst x = d
    · exact ⟨g,loops,done,inc,pot⟩
    push Not at done
    obtain ⟨x,hx⟩ := done
    have low := lt_of_le_of_ne (out x) hx
    have left : g.card < n*d := by
      rw [← side_sum g Prod.fst,← size,← card_univ,
        ← sum_const_nat (f := fun _ : V => d) (fun _ _ => rfl)]
      exact sum_lt_sum (fun z _ => out z) ⟨x,mem_univ _,low⟩
    obtain ⟨T,room,legal⟩ := space g size hd upper out x low
    obtain ⟨y,hy,good⟩ := choose_head g T x (fun y hy => (legal y hy).1) room hn hd b
    obtain ⟨fresh,ne,under⟩ := legal y hy
    refine ih (fuel-1) (by omega) (insert (x,y) g) (by rw [card_insert_of_notMem fresh]; omega)
      ?_ ?_ ?_ (good.trans_lt pot)
    · intro z hz
      rcases mem_insert.mp hz with eq|e
      · exact ne ((Prod.mk.inj eq).1.symm.trans (Prod.mk.inj eq).2)
      · exact loops z e
    · intro z
      rw [side_ins _ _ _ fresh]
      simp only
      split
      · subst z; exact low
      · simpa using out z
    · intro z
      rw [side_ins _ _ _ fresh]
      simp only
      split
      · subst z; exact under
      · simpa using inc z

omit [Fintype V] in
theorem used_eq (g : Arcs V) (out : ∀ x, side g Prod.fst x = d) (S : Finset V) :
    used g S = d * S.card := by
  let T := g.filter fun e => e.1 ∈ S
  have maps : ∀ e ∈ T, Prod.fst e ∈ S := fun _ h => (mem_filter.mp h).2
  have eq (x) (hx : x ∈ S) : (T.filter fun e => Prod.fst e = x) =
      (g.filter fun e => Prod.fst e = x) := by
    ext e
    simp only [T,mem_filter]
    grind
  have h := sum_fiberwise_of_maps_to maps (fun _ => (1 : ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at h
  change T.card = _
  rw [← h,mul_comm]
  exact sum_const_nat (fun x hx => by rw [eq x hx]; exact out x)

theorem sparse (size : Fintype.card V = n) (hd : 0 < d) (upper : 4*d ≤ n)
    (small : Small n d b) :
    ∃ g : Arcs V, (∀ x, (x,x) ∉ g) ∧ (∀ x, side g Prod.fst x = d) ∧
      (∀ y, side g Prod.snd y ≤ 2*d) ∧
      ∀ S : Finset V, 0 < S.card → S.card ≤ b → hits g S < 2*S.card := by
  obtain ⟨g,loops,out,inc,pot⟩ := fill size hd upper small
  refine ⟨g,loops,out,inc,?_⟩
  intro S hs le
  have key := z_large hd hs (sub_small small le)
  have bd : term n d g S < 1 := by
    refine lt_of_le_of_lt ?_ pot
    let j := S.card - 1
    have mem : S ∈ (univ : Finset V).powersetCard (j+1) :=
      mem_powersetCard.mpr ⟨subset_univ _,by dsimp [j]; omega⟩
    refine le_trans (single_le_sum (f := term n d g) (fun t _ => term_nn _ _ _ _) mem) ?_
    exact single_le_sum (f := fun i => ∑ s ∈ (univ : Finset V).powersetCard (i+1),
      term n d g s) (fun _ _ => sum_nonneg (fun _ _ => term_nn _ _ _ _))
        (mem_range.mpr (show j < b by dsimp [j]; omega))
  by_contra! h
  have tp : 0 < t d := by unfold t; positivity
  have zp : 0 < z n d S.card := by linarith
  unfold term at bd
  rw [used_eq g out S] at bd
  have test := pow_le_pow_right₀ key h
  apply bd.not_ge
  field_simp
  exact test

#print axioms start
#print axioms choose_head
#print axioms fill
#print axioms sparse
end
end SparseGraph
