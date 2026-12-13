import SmithVariation
import SmithMax
import SmithPrefix

/-! First variation of one edge in the deterministic Smith construction. -/
namespace SmithEdge
open SmithVariation SmithCompound SmithPrefix Finset
open scoped NNReal
noncomputable section

variable {K : Type*} [Field K] {n : ℕ} (v : Valuation K ℝ≥0)

/-- The sum of the k largest log singular numbers is represented by
the maximum over all nonzero k-minors. The row and column log lengths
change linearly with time. The empty minor contributes zero log cost. -/
def path (M : Matrix (Fin n) (Fin n) K) (a b : Fin n → ℝ) (k : ℕ) : ℝ → ℝ :=
  if k = 0 then fun _ => 0 else
    logMax (fun i j => v (compound k M i j))
      (fun i j => (∑ u ∈ i.val, a u) + (∑ u ∈ j.val, b u))

def logs (d : Fin n → K) (i : ℕ) : ℝ :=
  if h : i < n then Real.log (v (d ⟨i,h⟩)) else 0

def present (A : Matrix (Fin n) (Fin n) v.valuationSubring) (d : Fin n → K)
    (B : Matrix (Fin n) (Fin n) v.valuationSubring) :=
  A.map v.valuationSubring.subtype * Matrix.diagonal d * B.map v.valuationSubring.subtype

variable (d : Fin n → K) (hd : ∀ i, d i ≠ 0) (hs : Antitone (fun i => v (d i)))
    (A B : Matrix (Fin n) (Fin n) v.valuationSubring)
    (hA : ∃ L, L * A = 1) (hB : ∃ R, B * R = 1)

include hd hs hA hB in
theorem prefixValue (a b : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    let F := path v (present v A d B) a b k
    F 0 = ∑ i ∈ (front hk).val, Real.log (v (d i)) ∧
      DifferentiableWithinAt ℝ F (Set.Ici 0) 0 := by
  dsimp only [path]
  split
  next h =>
    subst k
    have hz : (front hk).val = ∅ := by ext i; simp
    rw [hz, sum_empty]
    exact ⟨rfl,differentiableWithinAt_const 0⟩
  next =>
    obtain ⟨hu,hm⟩ := SmithMax.exists_max_minor v k A d B hA hB (front hk)
      (best v d hd hs hk)
    rw [← SmithReduction.logProd v d hd]
    exact existsSlope _ _ (SmithReduction.prodPos v d hd _) hu hm

include hd hs hA hB in
theorem valid (a b : Fin n → ℝ) :
    let F := path v (present v A d B) a b
    SmithVariation.slope (F 0) = 0 ∧
      (∀ k ≤ n, DifferentiableWithinAt ℝ (F k) (Set.Ici 0) 0) ∧
      (∀ i < n, inc F i 0 = logs v d i) := by
  intro F
  have ht := prefixValue v d hd hs A B hA hB a b
  refine ⟨by simp [F, SmithVariation.slope, path],fun k hk => (ht k hk).2,?_⟩
  intro i hi
  have h : (front (show i+1 ≤ n from hi)).val =
      insert (⟨i,hi⟩ : Fin n) (front hi.le).val := by
    ext j
    simp only [mem_front, mem_insert, Fin.ext_iff]
    omega
  unfold inc F
  rw [(ht _ hi).1, (ht _ hi.le).1, h, sum_insert (by simp), logs, dite_eq_left hi]
  ring

include hd hs in
theorem ordered (i : ℕ) (hi : i+1 < n) :
    logs v d (i+1) ≤ logs v d i := by
  have hu : i < n := by omega
  rw [logs, logs, dite_eq_left hi, dite_eq_left hu]
  exact Real.log_le_log (NNReal.coe_pos.mpr (v.pos_iff.mpr (hd _)))
    (NNReal.coe_le_coe.mpr (hs (show (⟨i,hu⟩ : Fin n) ≤ ⟨i+1,hi⟩ by simp)))

include hd hs in
theorem gap {i : ℕ} (hi : i < n)
    (hg : i+1 = n ∨ logs v d (i+1) < logs v d i) :
    ∀ x ∈ (front (show i+1 ≤ n from hi)).val,
      ∀ y ∉ (front (show i+1 ≤ n from hi)).val, v (d y) < v (d x) := by
  intro x hx y hy
  rw [mem_front] at hx hy
  have hu : i+1 < n := by omega
  have he := hg.resolve_left hu.ne
  rw [logs, logs, dite_eq_left hu, dite_eq_left hi] at he
  have hlt : v (d ⟨i+1,hu⟩) < v (d ⟨i,hi⟩) := by
    by_contra! h
    exact he.not_ge (Real.log_le_log (NNReal.coe_pos.mpr (v.pos_iff.mpr (hd _)))
      (NNReal.coe_le_coe.mpr h))
  exact (hs (show (⟨i+1,hu⟩ : Fin n) ≤ y from le_of_not_gt hy)).trans_lt
    (hlt.trans_le (hs (show x ≤ (⟨i,hi⟩ : Fin n) from Nat.le_of_lt_succ hx)))

include hd hs hA hB in
/-- Each strict prefix splits. Both one-sided maxima and the joint
maximum are derived from the actual minors and the residue calculation. -/
theorem splitPrefix (a b : Fin n → ℝ) (i : ℕ) (hi : i < n)
    (hg : i+1 = n ∨ logs v d (i+1) < logs v d i) :
    let M := present v A d B
    SmithVariation.slope (path v M a b (i+1)) =
      SmithVariation.slope (path v M a 0 (i+1)) +
      SmithVariation.slope (path v M 0 b (i+1)) := by
  let k := i+1
  let f (z : Fin n → ℝ) (s : Set.powersetCard (Fin n) k) := ∑ u ∈ s.val, z u
  let p := front (show k ≤ n from hi)
  let W := fun x y => v (compound k (present v A d B) x y)
  have hD := SmithReduction.prodPos v d hd p.val
  obtain ⟨hu,x,y,hx,hy,hxy⟩ := SmithReduction.splitCompound v d hd k p
    (gap v d hd hs hi hg) A B hA hB (f a) (f b)
  have ht := (rightSlope W (fun s t => f a s + f b t) hD hu hxy).derivWithin
    (uniqueDiffWithinAt_Ici _)
  have hl := (rightSlope W (fun s _ => f a s) hD hu hx).derivWithin (uniqueDiffWithinAt_Ici _)
  have hr := (rightSlope W (fun _ t => f b t) hD hu hy).derivWithin (uniqueDiffWithinAt_Ici _)
  rw [← hl, ← hr] at ht
  simpa only [path, SmithVariation.slope, Nat.succ_ne_zero, ite_false, Pi.zero_apply,
    sum_const_zero, add_zero, zero_add] using ht

include hd hs hA hB in
/-- The full two-ended derivative identity for a Smith presentation.
All ties are allowed. The sum of log singular numbers is defined using
minors, so no regularity or slope assumptions enter the statement. -/
theorem twoEnded (hn : 0 < n) {p : ℝ} (hp : 0 < p) (a b : Fin n → ℝ) :
    let M := present v A d B
    SmithVariation.slope (edge n p (path v M a b)) =
      SmithVariation.slope (edge n p (path v M a 0)) +
      SmithVariation.slope (edge n p (path v M 0 b)) := by
  intro M
  refine splitEdge hn hp (logs v d) (ordered v d hd hs)
    (path v M a b) (path v M a 0) (path v M 0 b) ?_ (splitPrefix v d hd hs A B hA hB a b)
  intro F hF
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
  rcases hF with rfl | rfl | rfl <;> exact valid v d hd hs A B hA hB _ _

#print axioms prefixValue
#print axioms splitPrefix
#print axioms twoEnded
end
end SmithEdge
