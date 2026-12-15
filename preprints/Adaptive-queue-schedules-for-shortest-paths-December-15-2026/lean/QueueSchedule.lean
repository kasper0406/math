import QueueCount

/-! The order in which the first h positions finish on each chain is
determined by the scan sequence alone. -/
namespace QueueChain
open Finset
variable {r h K : ℕ}

abbrev World (r : ℕ) := Fin r → State
abbrev Job (r : ℕ) := Fin r × ℕ
abbrev Plan (r : ℕ) := List (Job r)

def advance (h : ℕ) (s : World r) (z : Job r) : World r :=
  fun i => if i = z.1 then scan (2*h) (s i) z.2 else s i

def finish (h : ℕ) (s : World r) : Plan r → World r
  | [] => s
  | z::zs => finish h (advance h s z) zs

def work (h : ℕ) : Plan r → ℕ
  | [] => 0
  | z::zs => pay (2*h) z.2 + work h zs

def time (h : ℕ) (s : World r) (xs : Plan r) (j : Fin h) (i : Fin r) : ℕ :=
  if j.val < (s i).k then 0 else
    match xs with
    | [] => 1
    | z::zs => time h (advance h s z) zs j i + 1

theorem pos_time (s : World r) (xs : Plan r) (j : Fin h) (i : Fin r) :
    0 < time h s xs j i ↔ (s i).k ≤ j.val := by
  rw [time.eq_def]
  cases xs <;> split <;> simp <;> omega

theorem distinct {s : World r} {xs : Plan r} (j : Fin h)
    (done : ∀ i, h ≤ (finish h s xs i).k) {a b : Fin r}
    (ha : (s a).k ≤ j.val) (hb : (s b).k ≤ j.val)
    (eq : time h s xs j a = time h s xs j b) : a = b := by
  induction xs generalizing s with
  | nil => have := done a; simp [finish] at this; omega
  | cons z zs ih =>
    rw [time, time] at eq
    simp only [ha.not_gt,hb.not_gt,↓reduceIte,Nat.add_right_cancel_iff] at eq
    by_cases hz : 0 < time h (advance h s z) zs j a
    · exact ih done ((pos_time _ _ _ _).mp hz)
        ((pos_time _ _ _ _).mp (eq ▸ hz)) eq
    · have h1 := mt (pos_time _ _ _ _).mpr hz
      have h2 := mt (pos_time (advance h s z) zs j b).mpr (by rwa [← eq])
      have ea : a = z.1 := by by_contra ne; simp [advance,ne,ha] at h1
      have eb : b = z.1 := by by_contra ne; simp [advance,ne,hb] at h2
      exact ea.trans eb.symm

def index (f : Fin r → ℕ) (i : Fin r) : Fin r :=
  ⟨(univ.filter (fun a => f a < f i)).card, by
    have hh : univ.filter (fun a => f a < f i) ⊂ (univ : Finset (Fin r)) := by
      exact ⟨filter_subset _ _,fun h => (lt_irrefl _) ((mem_filter.mp
        (h (mem_univ i))).2)⟩
    simpa using card_lt_card hh⟩

theorem index_strict {f : Fin r → ℕ} {a b : Fin r} (lt : f a < f b) :
    index f a < index f b := by
  apply Fin.mk_lt_mk.mpr
  apply card_lt_card
  constructor
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.trans lt⟩
  · intro h
    exact (lt_irrefl _) (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ a,lt⟩))).2

def Ordered (o : Family r h) (s : World r) (xs : Plan r) :=
  ∀ (j : Fin h) (i a : Fin r), (s i).k ≤ j.val → o j i ≤ o j a →
    (s a).k ≤ j.val ∧ time h s xs j i ≤ time h s xs j a

theorem order_exists {xs : Plan r}
    (done : ∀ i, h ≤ (finish h (fun _ => start (2*h)) xs i).k) :
    ∃ o : Family r h, Ordered o (fun _ => start (2*h)) xs := by
  let f (j : Fin h) := time h (fun _ : Fin r => start (2*h)) xs j
  have inj (j : Fin h) : Function.Injective (index (f j)) := by
    intro a b eq
    rcases lt_trichotomy (f j a) (f j b) with lt|same|gt
    · exact ((index_strict lt).ne eq).elim
    · exact distinct j done (by simp [start]) (by simp [start]) same
    · exact ((index_strict gt).ne eq.symm).elim
  refine ⟨fun j => Equiv.ofBijective _ ((inj j).bijective_of_finite),?_⟩
  intro j i a _ le
  refine ⟨by simp [start],?_⟩
  exact le_of_not_gt fun gt => (index_strict gt).not_ge le

theorem ordered_tail {s : World r} {z : Job r} {zs : Plan r} {o : Family r h}
    (hord : Ordered o s (z::zs)) : Ordered o (advance h s z) zs := by
  intro j i a hi le
  have prev : (s i).k ≤ j.val := by
    simp only [advance] at hi
    split at hi
    · simp only [scan] at hi
      split at hi <;> omega
    · exact hi
  obtain ⟨ha,lt⟩ := hord j i a prev le
  rw [time, time] at lt
  simp only [prev.not_gt,ha.not_gt,↓reduceIte,Nat.add_le_add_iff_right] at lt
  exact ⟨(pos_time _ _ _ _).mp (((pos_time _ _ _ _).mpr hi).trans_le lt),lt⟩

def pos (π : Family r h) (i : Fin r) (j : ℕ) :=
  if hj : j < h then π ⟨j,hj⟩ i else i

def weight (π : Family r h) (i : Fin r) (j : ℕ) :=
  (2*h+1)*((2*h+2)*(r+1) + j*(r+1) + (pos π i j).val)

def label (π : Family r h) (s : World r) (i : Fin r) (j : ℕ) :=
  weight π i j + (s i).gap j

theorem layer_lt {π : Family r h} {s : World r} {i a : Fin r} {j l : ℕ}
    (legal : Legal (2*h) (s i)) (hj : j ≤ 2*h) (lt : j < l) :
    label π s i j < label π s a l := by
  have b := (pos π i j).isLt
  have c := Nat.mul_le_mul_right (r+1) lt
  rw [Nat.succ_mul] at c
  have g : (2*h+2)*(r+1) + j*(r+1) + (pos π i j).val + 1 ≤
      (2*h+2)*(r+1) + l*(r+1) + (pos π a l).val := by omega
  have hu := Nat.mul_le_mul_left (2*h+1) g
  rw [Nat.mul_add (2*h+1) (_ + _) 1, Nat.mul_one] at hu
  have cap := legal.bounded _ hj
  unfold label weight
  omega

theorem within_lt {π : Family r h} {s : World r} {i a : Fin r} {j : Fin h}
    (legal : Legal (2*h) (s i)) (lt : π j i < π j a) :
    label π s i j.val < label π s a j.val := by
  have g : (2*h+2)*(r+1) + j.val*(r+1) + (π j i).val + 1 ≤
      (2*h+2)*(r+1) + j.val*(r+1) + (π j a).val := by omega
  have hu := Nat.mul_le_mul_left (2*h+1) g
  rw [Nat.mul_add (2*h+1) (_ + _) 1, Nat.mul_one] at hu
  have cap := legal.bounded j.val (by omega)
  simp only [label,weight,pos,j.isLt,↓reduceDIte,Fin.eta]
  omega

/-- Count only one smaller pending label per competing chain.
This permits at least all of the globally cheapest K pending records. -/
def cheaper (π : Family r h) (s : World r) (z : Job r) :=
  univ.filter (fun a => (s a).k ≤ 2*h ∧
    label π s a (s a).k < label π s z.1 z.2)

def escape (π : Family r h) (K : ℕ) (s : World r) (z : Job r) : ℕ :=
  if z.2+1 ∈ (s z.1).q ∧ K ≤ (cheaper π s z).card then 1 else 0

def jumps (π : Family r h) (K : ℕ) (s : World r) : Plan r → ℕ
  | [] => 0
  | z::zs => escape π K s z + jumps π K (advance h s z) zs

def completes (h : ℕ) (s : World r) : Plan r → Prop
  | [] => ∀ i, (s i).gap (2*h) = 0
  | z::zs => z.2 ∈ (s z.1).q ∧
      completes h (advance h s z) zs

variable {s : World r} {o π : Family r h} {z : Job r} {zs : Plan r}

theorem order_step (legal : ∀ i, Legal (2*h) (s i)) (mem : z.2 ∈ (s z.1).q)
    (ord : Ordered o s (z::zs)) (early : (s z.1).k < h)
    (priority : (cheaper π s z).card < K) :
    behind o K z.1 (s z.1).k ∨ z.2 = (s z.1).k ∧ ¬big o π K z.1 (s z.1).k := by
  let t : Fin h := ⟨(s z.1).k,early⟩
  have rem (a : Fin r) (ha : o t z.1 ≤ o t a) : (s a).k ≤ t.val :=
    (ord t _ a le_rfl ha).1
  by_cases eq : z.2 = (s z.1).k
  · right
    refine ⟨eq,?_⟩
    rintro ⟨j,hj,large⟩
    have e : j = t := Fin.ext hj
    rw [e] at large
    have inc : (before (o t) (π t) z.1).image (π t).symm ⊆ cheaper π s z := by
      intro a ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      obtain ⟨sm,ho⟩ := mem_filter.mp hv
      have prior := rem _ ho
      refine mem_filter.mpr ⟨mem_univ _,by omega,?_⟩
      rcases prior.eq_or_lt with same | lt
      · rw [same,show z.2 = t.val from eq]
        apply within_lt (legal _)
        rwa [Equiv.apply_symm_apply, ← mem_Iio]
      · apply layer_lt (legal _) (by omega)
        exact lt.trans_eq eq.symm
    have le := card_le_card inc
    rw [card_image_of_injective _ (π t).symm.injective] at le
    exact priority.not_ge (large.trans le)
  · left
    refine ⟨t,rfl,?_⟩
    have lo := ((legal z.1).limits _ mem).1
    have inc : (Ici (o t z.1)).image (o t).symm ⊆ cheaper π s z := by
      intro a ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      have prior := rem ((o t).symm v) (by rwa [Equiv.apply_symm_apply,← mem_Ici])
      change (s ((o t).symm v)).k ≤ (s z.1).k at prior
      exact mem_filter.mpr ⟨mem_univ _,by omega, layer_lt (legal _) (by omega) (by omega)⟩
    have le := card_le_card inc
    rw [card_image_of_injective _ (o t).symm.injective, Fin.card_Ici] at le
    omega

theorem valid_next (legal : ∀ i, Legal (2*h) (s i)) (mem : z.2 ∈ (s z.1).q) :
    ∀ i, Legal (2*h) (advance h s z i) := by
  intro i
  by_cases e : i = z.1
  · subst i
    simpa [advance] using preserve (legal _) mem
  · simpa [advance,e] using legal i

theorem sufficient {xs : Plan r} (legal : ∀ i, Legal (2*h) (s i)) (ad : completes h s xs) :
    ∀ i, h ≤ (finish h s xs i).k := by
  induction xs generalizing s with
  | nil => exact fun i => exact_requires_progress (legal i) (ad i)
  | cons z zs ih =>
    obtain ⟨mem,ok⟩ := ad
    exact ih (valid_next legal mem) ok

theorem project (π : Family r h) (K : ℕ) {xs : Plan r} (legal : ∀ i, Legal (2*h) (s i))
    (ord : Ordered o s xs) (ad : completes h s xs) :
    ∃ w : Fin r → ℕ, (∑ i, w i) ≤ work h xs + h * jumps π K s xs ∧
      ∀ i, Service h (big o π K i) (behind o K i) (s i) (w i) := by
  induction xs generalizing s with
  | nil =>
    exact ⟨fun _ => 0,by simp [work,jumps],fun i => .stop (exact_requires_progress (legal i) (ad i))⟩
  | cons z zs ih =>
    obtain ⟨mem,ok⟩ := ad
    obtain ⟨w,hw,serv⟩ := ih (valid_next legal mem) (ordered_tail ord) ok
    refine ⟨fun i => (if i = z.1 then pay (2*h) z.2 + h * escape π K s z else 0)+w i,?_,?_⟩
    · simp only [sum_add_distrib,work,jumps,Nat.mul_add,sum_ite_eq',mem_univ,↓reduceIte]
      omega
    intro i
    by_cases e : i = z.1
    · subst i
      simp only [↓reduceIte]
      by_cases early : (s z.1).k < h
      · apply Service.next early mem
        · by_cases hidden : z.2+1 ∈ (s z.1).q
          · by_cases rank : (cheaper π s z).card < K
            · exact (order_step legal mem ord early rank).imp_right (fun g => Or.inr (Or.inr g))
            · exact Or.inr (Or.inl (by simp [escape,hidden,le_of_not_gt rank]))
          · exact Or.inr (Or.inr (Or.inl hidden))
        · simpa [advance] using serv z.1
      · exact .stop (by omega)
    · simpa [advance,e] using serv i

def success (π : Family r h) (K W : ℕ) (xs : Plan r) :=
  work h xs + h * jumps π K (fun _ => start (2*h)) xs ≤ W ∧ completes h (fun _ => start (2*h)) xs

theorem one_plan (xs : Plan r) {W B R : ℕ} (fact : r = R*K) (hr : 0 < R)
    (hh : 0 < h) (budget : 16*W+r*(h*(h/16))+h*h*(h*K) ≤ h*B)
    (A : Finset (Family r h)) (ok : ∀ π ∈ A, success π K W xs) :
    A.card ≤ 2^(r*h) * (R^B * K^(r*h)) := by
  by_cases ne : A.Nonempty
  · obtain ⟨π,hπ⟩ := ne
    obtain ⟨o,ord⟩ := order_exists (sufficient (fun _ => init _) (ok _ hπ).2)
    apply leaf_bound o fact hr hh budget
    intro ρ hρ
    obtain ⟨w,hw,serv⟩ := project ρ K (fun _ => init _) ord (ok ρ hρ).2
    exact ⟨w,hw.trans (ok _ hρ).1,serv⟩
  · simp [not_nonempty_iff_eq_empty.mp ne]

#print axioms order_exists
#print axioms order_step
#print axioms project
#print axioms one_plan
end QueueChain
