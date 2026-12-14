import SparseWorst

/-! Source edges are initialized for free. A fixed sequence then performs
one min-plus update at each step. The final theorem quantifies over every
sequence after fixing the graph and the family of positive two-price tests. -/
namespace SparseWords
noncomputable section
open Finset SparseGraph
open scoped Classical
variable {V : Type} {v : V} {n b l i t : ℕ} {p : List V} {g : Arcs V}
variable {X : ℕ → V} {S : ℕ → V × V}

def seed (X : ℕ → V) (l : ℕ) (u : V) := if u = X 0 then 1 else l+2

def cost (X : ℕ → V) (l : ℕ) (u w : V) :=
  if ∃ j < l, u = X j ∧ w = X (j+1) then 1 else l+2

def run (X : ℕ → V) (l : ℕ) (S : ℕ → V × V) : ℕ → V → ℕ
  | 0 => seed X l
  | t+1 => fun w => if (S t).2 = w then
      min (run X l S t w) (run X l S t (S t).1 + cost X l (S t).1 (S t).2)
    else run X l S t w

inductive Trip (g : Arcs V) (X : ℕ → V) (l : ℕ) : V → ℕ → Prop where
  | direct (u : V) : Trip g X l u (seed X l u)
  | step {u w : V} {z : ℕ} : Trip g X l u z → (u,w) ∈ g →
      Trip g X l w (z + cost X l u w)

def Distinct (X : ℕ → V) (l : ℕ) :=
  ∀ i ≤ l, ∀ j ≤ l, X i = X j → i = j

theorem pointwise (v : V) (len : p.length = l+1) (nd : p.Nodup) :
    Distinct (readAt v p) l := by
  intro i hi j hj eq
  simp only [readAt,List.getElem?_eq_getElem (show i < p.length by omega),
    List.getElem?_eq_getElem (show j < p.length by omega),Option.getD_some] at eq
  exact nd.getElem_inj_iff.mp eq

theorem along (v : V) (len : p.length = l+1) (path : p.IsChain (arc g)) :
    ∀ j < l, (readAt v p j,readAt v p (j+1)) ∈ g := by
  intro j hj
  simp only [readAt,List.getElem?_eq_getElem (show j < p.length by omega),
    List.getElem?_eq_getElem (show j+1 < p.length by omega),Option.getD_some]
  exact path.getElem j (by omega)

theorem attain (path : ∀ j < l, (X j,X (j+1)) ∈ g) (hi : i ≤ l) :
    Trip g X l (X i) (i+1) := by
  induction i with
  | zero => simpa [seed] using Trip.direct (g := g) (X := X) (l := l) (X 0)
  | succ i ih =>
    have e : cost X l (X i) (X (i+1)) = 1 :=
      ite_eq_left (show ∃ j < l, X i = X j ∧ X (i+1) = X (j+1) from ⟨i,hi,rfl,rfl⟩)
    simpa only [e] using Trip.step (ih (by omega)) (path i hi)

theorem optimal (nd : Distinct X l) {u z} (p : Trip g X l u z)
    (hi : i ≤ l) (atv : u = X i) : i+1 ≤ z := by
  induction p generalizing i with
  | direct u =>
    unfold seed
    split
    · rename_i h
      have := nd i hi 0 (by omega) (atv.symm.trans h)
      omega
    · omega
  | @step u w z _ e ih =>
    unfold cost
    split
    · rename_i h
      obtain ⟨j,hj,eq,next⟩ := h
      have := nd i hi (j+1) hj (atv.symm.trans next)
      have := ih (i := j) (by omega) eq
      omega
    · omega

def Embedded (X : ℕ → V) (S : ℕ → V × V) (i t : ℕ) :=
  ∃ f : ℕ → ℕ, Monotone f ∧ ∀ j < i, f j < t ∧ S (f j) = (X j,X (j+1))

theorem extend (prev : Embedded X S i t) (e : S t = (X i,X (i+1))) :
    Embedded X S (i+1) (t+1) := by
  obtain ⟨f,mono,vis⟩ := prev
  refine ⟨fun j => if j < i then f j else t,?_,?_⟩
  · intro a b le
    dsimp
    split <;> split
    · exact mono le
    · rename_i lt _
      exact (vis a lt).1.le
    · omega
    · exact le_rfl
  · intro j hj
    by_cases h : j < i
    · simpa only [ite_eq_left h] using
        (show f j < t+1 ∧ S (f j) = (X j,X (j+1)) from
          ⟨(vis j h).1.trans (Nat.lt_succ_self _),(vis j h).2⟩)
    · obtain rfl : j = i := by omega
      simp [e]

theorem cheap (nd : Distinct X l) (hi : i ≤ l) (val : run X l S t (X i) ≤ l+1) :
    Embedded X S i t := by
  induction t generalizing i with
  | zero =>
    simp only [run,seed] at val
    split at val
    · rename_i h
      have eq := nd i hi 0 (by omega) h
      subst i
      exact ⟨fun _ => 0,monotone_const,by simp⟩
    · omega
  | succ t ih =>
    by_cases before : run X l S t (X i) ≤ l+1
    · obtain ⟨f,mono,vis⟩ := ih hi before
      exact ⟨f,mono,fun j hj => ⟨(vis j hj).1.trans (Nat.lt_succ_self _),(vis j hj).2⟩⟩
    simp only [run] at val
    split at val
    · rename_i eq
      unfold cost at val
      split at val
      · rename_i h
        obtain ⟨j,hj,tail,head⟩ := h
        have same := nd i hi (j+1) hj (eq.symm.trans head)
        subst i
        refine extend (ih (by omega) ?_) (Prod.ext tail head)
        rw [← tail]
        omega
      · omega
    · contradiction

def chunk (g : Arcs V) (S : ℕ → V × V) (b j : ℕ) :=
  g ∩ (Ico (j*b) ((j+1)*b)).image S

theorem chunk_size (g : Arcs V) (S : ℕ → V × V) (b j : ℕ) :
    chunk g S b j ⊆ g ∧ (chunk g S b j).card ≤ b := by
  refine ⟨inter_subset_left,le_trans (card_le_card inter_subset_right)
    (le_trans card_image_le ?_)⟩
  rw [Nat.card_Ico,Nat.succ_mul]
  omega

theorem fit (nd : Distinct X l) (path : ∀ j < l, (X j,X (j+1)) ∈ g)
    (bp : 0 < b) (time : t ≤ l*b) (val : run X l S t (X l) = l+1) :
    ∃ σ, Fits (fun j => arc (chunk g S b j)) (fun _ : Unit => X) l () σ := by
  obtain ⟨f,mono,vis⟩ := cheap nd le_rfl val.le
  refine ⟨fun i => f i / b,fun _ _ h => Nat.div_le_div_right (mono h),?_⟩
  intro i hi
  obtain ⟨lt,eq⟩ := vis i hi
  refine ⟨(Nat.div_lt_iff_lt_mul bp).mpr (lt.trans_le time),
    mem_inter.mpr ⟨path i hi,mem_image.mpr ⟨f i,mem_Ico.mpr ⟨Nat.div_mul_le_self _ _,?_⟩,eq⟩⟩⟩
  rw [mul_comm]
  exact Nat.lt_mul_div_succ _ bp

def Success (v : V) (l T : ℕ) (S : ℕ → V × V) (p : List V) :=
  ∃ t ≤ T, run (readAt v p) l S t (readAt v p l) = l + 1

/-- A common two-weight family, a shortest-path certificate for each test,
and an upper bound on the number of successes of every fixed sequence. -/
def Hard (V : Type) (n l : ℕ) :=
  ∃ (v : V) (g : Arcs V) (P : Finset (List V)),
    (∀ x, (x,x) ∉ g) ∧ g.card = n*131072 ∧ 32768^l ≤ P.card ∧
    (∀ p ∈ P, p.length = l+1 ∧ p.Nodup ∧ p.IsChain (arc g) ∧
      Trip g (readAt v p) l (readAt v p l) (l+1) ∧
      ∀ z, Trip g (readAt v p) l (readAt v p l) z → l+1 ≤ z) ∧
    ∀ S : ℕ → V × V,
      4^l * (P.filter (Success v l (4*l*l) S)).card ≤ 2*n*P.card

theorem finite_lower [Fintype V] (v : V) (size : Fintype.card V = n)
    (large : 4*131072 ≤ n) (small : Small n 131072 (2*l)) (bs : 2*l ≤ n)
    (lp : 0 < l) : Hard V n l := by
  obtain ⟨g,P,loops,cnt,num,paths,block⟩ :=
    hard_family v size large small bs (by omega) le_rfl
  refine ⟨v,g,P,loops,cnt,num,?_,?_⟩
  · intro p hp
    obtain ⟨len,nd,path⟩ := paths p hp
    exact ⟨len,nd,path,attain (along v len path) le_rfl,
      fun z trip => optimal (pointwise v len nd) trip le_rfl rfl⟩
  intro S
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    (block (chunk g S (2*(2*l))) (chunk_size g S _))
  intro p hp
  obtain ⟨mem,t,time,val⟩ := mem_filter.mp hp
  obtain ⟨len,nd,path⟩ := paths p mem
  rw [show 4*l*l = l * (2*(2*l)) by ring] at time
  obtain ⟨σ,ms,good⟩ := fit (pointwise v len nd) (along v len path) (by omega) time val
  exact mem_filter.mpr ⟨mem,σ,ms,good⟩

/-- For every sufficiently large core size n the finite theorem applies
with path length floor(n/K), for one absolute K. -/
theorem quadratic :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, K ≤ n → Hard (Fin n) n (n / K) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (128 * Real.exp 1 ^ 2 * (131072 : ℝ)^2)
  let K := k + 524288
  have pos : 0 < K := by unfold K; omega
  refine ⟨K,pos,?_⟩
  intro n hn
  have big : 524288 ≤ n := by unfold K at hn; omega
  have prod := Nat.mul_div_le n K
  have two : 2*(n/K) ≤ n := le_trans
    (Nat.mul_le_mul_right _ (show 2 ≤ K by unfold K; omega)) prod
  refine finite_lower (⟨0,by omega⟩ : Fin n) (Fintype.card_fin _) big ?_ two
    (Nat.div_pos hn pos)
  have lim : 128 * Real.exp 1 ^ 2 * (131072 : ℝ)^2 ≤ K :=
    hk.le.trans (Nat.cast_le.mpr (by unfold K; omega))
  have top : (K : ℝ) * ((n / K : ℕ) : ℝ) ≤ n := by exact_mod_cast prod
  unfold SparseGraph.Small
  push_cast
  linarith only [top,mul_le_mul_of_nonneg_right lim
    (Nat.cast_nonneg (α := ℝ) (n/K))]

#print axioms attain
#print axioms optimal
#print axioms cheap
#print axioms fit
#print axioms finite_lower
#print axioms quadratic
end
end SparseWords
