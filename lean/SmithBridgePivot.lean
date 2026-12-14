import SmithBridgeSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! If a row family has no last pivot at j, the j-th coordinate
is eliminated by subtracting combinations of higher coordinates. -/
namespace SmithMixed.Flag.Bridge
open Price Finset Matrix
noncomputable section

variable {K B T : Type} [Field K] [Fintype B] [DecidableEq B] [Fintype T]

def combine (X : T → B → K) (w : T → K) (i : B) := ∑ t, w t * X t i

def Pivot (g : B → ℕ) (X : T → B → K) (i : B) :=
  ∃ w, combine X w i ≠ 0 ∧ ∀ j, combine X w j ≠ 0 → g j ≤ g i

def coord (X : T → B → K) (i : B) : Module.Dual K (T → K) where
  toFun w := combine X w i
  map_add' u v := by simp [combine,add_mul,sum_add_distrib]
  map_smul' a v := by simp [combine,mul_sum,mul_assoc]

omit [DecidableEq B] in
theorem dependent {g : B → ℕ} {X : T → B → K} {i : B} (h : ¬ Pivot g X i) :
    ∃ c : B → K, (∀ j, c j ≠ 0 → g i < g j) ∧ ∀ t, ∑ j, c j * X t j = X t i := by
  classical
  let V := fun j => if g i < g j then coord X j else 0
  let S := Submodule.span K (Set.range V)
  have he : coord X i ∈ S := by
    have hu : S.dualCoannihilator.dualAnnihilator = S :=
      Subspace.dualCoannihilator_dualAnnihilator_eq
    rw [← hu,Submodule.mem_dualAnnihilator]
    intro w hw
    by_contra hn
    apply h
    refine ⟨w,hn,fun j hj => le_of_not_gt fun hlt => ?_⟩
    have hh : V j ∈ S := Submodule.subset_span (Set.mem_range_self _)
    have hz : V j w = 0 := (Submodule.mem_dualCoannihilator _).mp hw _ hh
    rw [show V j = coord X j from ite_eq_left hlt] at hz
    exact hj hz
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp he
  refine ⟨fun j => if g i < g j then c j else 0,fun j h => by_contra fun hh => h (ite_eq_right hh),?_⟩
  intro t
  let w := fun u => if t = u then (1:K) else 0
  have he (j : B) : coord X j w = X t j := by simp [coord,combine,w]
  have hh := DFunLike.congr_fun hc w
  rw [LinearMap.sum_apply,he] at hh
  refine Eq.trans (sum_congr rfl fun j _ => ?_) hh
  by_cases hj : g i < g j <;> simp [V,hj,he]

theorem eliminate (q : Law B) (g : B → ℕ) (hi : Function.Injective g)
    (ho : ∀ i j, q.w i < q.w j → g i < g j) (X : T → B → K) :
    ∃ N : Matrix B B K, Adapted q N ∧
      ∀ i t, ∑ j, N i j * X t j ≠ 0 → Pivot g X i := by
  classical
  have row (i : B) : ∃ c : B → K, (∀ j, c j ≠ 0 → g i < g j) ∧
      (¬ Pivot g X i → ∀ t, ∑ j, c j * X t j = X t i) := by
    by_cases h : Pivot g X i
    · exact ⟨0,by simp,fun hn => (hn h).elim⟩
    obtain ⟨c,hc,he⟩ := dependent h
    exact ⟨c,hc,fun _ => he⟩
  choose c hc he using row
  let N := Matrix.of fun i j => (if i = j then 1 else 0) - c i j
  have ht (i j) (h : N i j ≠ 0) : g i ≤ g j := by
    by_cases hh : i = j
    · rw [hh]
    exact (hc i j (fun hn => h (by simp [N,hh,hn]))).le
  refine ⟨N,⟨?_,fun i j h => le_of_not_gt fun hlt => (ho _ _ hlt).not_ge (ht _ _ h)⟩,?_⟩
  · rw [tri_det hi ht]
    exact prod_ne_zero_iff.mpr fun i _ => by
      have hh : c i i = 0 := by_contra fun hn => (lt_irrefl _ (hc _ _ hn))
      simp [N,hh]
  intro i t hn
  by_contra hh
  apply hn
  simp [N,sub_mul,sum_sub_distrib,he i hh t]

#print axioms eliminate
end
end SmithMixed.Flag.Bridge
