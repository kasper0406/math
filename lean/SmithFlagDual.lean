import SmithFlag
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-! Finite support separation and transfer of balance from refined tests. -/
namespace SmithMixed.Flag
open Price Finset
noncomputable section

variable {K L E : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E]
    {A : L → Type} [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]

def incidence (x : ∀ l, A l) : Sigma A → ℝ :=
  ∑ l, Pi.single ⟨l,x l⟩ 1

def coordinates (p : ∀ l, Law (A l)) (u : Sigma A) := (p u.1).w u.2

omit [∀ l, Fintype (A l)] in
theorem incidence_apply (x : ∀ l, A l) (l : L) (i : A l) :
    incidence x ⟨l,i⟩ = if x l = i then 1 else 0 := by
  rw [incidence,Finset.sum_apply,sum_eq_single l]
  · simp [Pi.single_apply,eq_comm]
  · intro j _ hj
    exact Pi.single_eq_of_ne (fun h => hj (congrArg Sigma.fst h.symm)) _
  · simp

theorem coordinates_sum (p : ∀ l, Law (A l)) :
    coordinates p = ∑ l, ∑ i, (p l).w i • (Pi.single ⟨l,i⟩ 1 : Sigma A → ℝ) := by
  rw [← Fintype.sum_sigma' (fun l i => (p l).w i • (Pi.single ⟨l,i⟩ 1 : Sigma A → ℝ))]
  funext u
  simp [coordinates, Finset.sum_apply,Pi.single_apply]

theorem hull_carries {T : (∀ l, A l) → K} {p : ∀ l, Law (A l)}
    (h : coordinates p ∈ convexHull ℝ (incidence '' {x | T x ≠ 0})) :
    Carries T p := by
  obtain ⟨J,inst,w,y,hw,ht,hy,hs⟩ := mem_convexHull_iff_exists_fintype.mp h
  choose x hn he using hy
  let q : Law J := ⟨w,hw,ht⟩
  refine ⟨q.map x,fun l => ?_,fun v hv hz => ?_⟩
  · rw [Law.map_map]
    have hcoord (i : A l) :
        (q.map (fun j => x j l)).w i = (p l).w i := by
      have hh := congrFun hs ⟨l,i⟩
      rw [Finset.sum_apply] at hh
      unfold Law.map
      refine Eq.trans (sum_congr rfl fun j _ => ?_) hh
      rw [← he,Pi.smul_apply,incidence_apply]
      by_cases hj : x j l = i <;> simp [hj,q]
    exact Law.ext_mean _ _ fun f => sum_congr rfl fun i _ =>
      congrArg (· * f i) (hcoord i)
  · have hne (j : J) : x j ≠ v := fun hx => hn j (hx.symm ▸ hz)
    exact hv.ne' (by simp [Law.map,hne])

/-- Separation of the finite incidence hull. This supplies the missing
converse to the filtration bounds in `Carries.test`. -/
theorem carries_iff {T : (∀ l, A l) → K} {p : ∀ l, Law (A l)} :
    Carries T p ↔ ∀ (z : ∀ l, A l → ℝ) (b : ℝ),
      (∀ x, T x ≠ 0 → b ≤ ∑ l, z l (x l)) → b ≤ ∑ l, (p l).mean (z l) := by
  refine ⟨fun h => h.test,fun h => hull_carries ?_⟩
  by_contra hn
  have hc := ((Set.toFinite {x | T x ≠ 0}).image incidence).isCompact_convexHull ℝ
  obtain ⟨f,b,hlt,hb⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) hc.isClosed hn
  let z := fun (l : L) (i : A l) => f (Pi.single ⟨l,i⟩ 1)
  apply hlt.not_ge
  have hl (x : ∀ l, A l) (hx : T x ≠ 0) : b ≤ ∑ l, z l (x l) := by
    have hh := hb (incidence x) (subset_convexHull ℝ _ ⟨x,hx,rfl⟩)
    simpa only [z,incidence,map_sum] using hh.le
  rw [coordinates_sum]
  simpa only [z,Law.mean,map_sum,map_smul,smul_eq_mul] using h z b hl

omit [∀ l, DecidableEq (A l)] in
theorem act_mul (t : Chart E A) (c : E → K) (N M : ∀ l, Matrix (A l) (A l) K)
    (x : ∀ l, A l) :
    act t c (fun l => N l * M l) x =
      ∑ y : ∀ l, A l, (∏ l, N l (x l) (y l)) * act t c M y := by
  simp only [act, Matrix.mul_apply,Fintype.prod_sum,prod_mul_distrib,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun e _ => mul_left_comm _ _ _

omit [∀ l, DecidableEq (A l)] in
theorem test_change {t : Chart E A} {c : E → K} {M : ∀ l, Matrix (A l) (A l) K}
    {z : ∀ l, A l → ℝ} {b : ℝ} (hb : ∀ x, act t c M x ≠ 0 → b ≤ ∑ l, z l (x l))
    {N : ∀ l, Matrix (A l) (A l) K} {w : ∀ l, A l → ℝ}
    (hN : ∀ l i j, N l i j ≠ 0 → z l j ≤ w l i) :
    ∀ x, act t c (fun l => N l * M l) x ≠ 0 → b ≤ ∑ l, w l (x l) := by
  classical
  intro x hx
  by_contra hn
  apply hx
  rw [act_mul]
  refine sum_eq_zero fun y _ => ?_
  by_contra hne
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hne
  exact hn ((hb y hr).trans (sum_le_sum fun l _ =>
    hN l _ _ (prod_ne_zero_iff.mp hl l (mem_univ _))))

variable {α : Type} [LinearOrder α]

/-- For every refining score a, test only changes that preserve its
increasing flag. The target marginals are still p. -/
def Refined (t : Chart E A) (c : E → K) (p : ∀ l, Law (A l))
    (a : ∀ l, A l → α) : Prop :=
  ∀ M : ∀ l, Matrix (A l) (A l) K,
    (∀ l, (M l).det ≠ 0 ∧ ∀ i j, M l i j ≠ 0 → a l i ≤ a l j) →
      Carries (act t c M) p

theorem refine_iff {t : Chart E A} {c : E → K} {p : ∀ l, Law (A l)}
    {a : ∀ l, A l → α} (ha : ∀ l i j, (p l).w i < (p l).w j → a l i < a l j) :
    FlagBalance t c p ↔ Refined t c p a := by
  constructor
  · intro h M hM
    exact h M (fun l => ⟨(hM l).1,fun i j hij =>
      le_of_not_gt fun h' => (ha _ _ _ h').not_ge ((hM l).2 _ _ hij)⟩)
  · intro h M hM
    apply carries_iff.mpr
    intro z b hb
    choose N σ hs hz hd he using fun l => split (hM l) (z l) (a l) (ha l)
    let w := fun l i => z l (σ l i)
    have htest := h (fun l => N l * M l) (fun l => ⟨hd l,he l⟩)
    have hw (l : L) : (p l).mean (w l) = (p l).mean (z l) :=
      (Law.mean_map _ _ _).symm.trans (congrArg (fun q => q.mean (z l))
        (law_perm (p l) (σ l) (hs l)))
    simpa only [hw] using htest.test w b (test_change hb hz)

variable {I J F : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)] [Fintype F]

/-- Separate pair blocks in the sense of Barez, Lemma 4.1. -/
def PairBlock (p : Law I) (r : Law J) (M : Matrix (I × J) (I × J) K) : Prop :=
  M.det ≠ 0 ∧ ∀ i j, M i j ≠ 0 → p.w i.1 = p.w j.1 ∧ r.w i.2 = r.w j.2

def PairBalance (t : Chart E A) (s : Chart F B) (c : E → K) (d : F → K)
    (p : ∀ l, Law (A l)) (r : ∀ l, Law (B l)) : Prop :=
  ∀ M : ∀ l, Matrix (A l × B l) (A l × B l) K,
    (∀ l, PairBlock (p l) (r l) (M l)) →
    Carries (act (t.prod s) (fun x => c x.1 * d x.2) M) (fun l => (p l).prod (r l))

#print axioms carries_iff
#print axioms act_mul
#print axioms refine_iff
end
end SmithMixed.Flag
