import SmithFlagRepeat
import SmithFilterRank
import Mathlib.Data.Nat.Pairing

/-! Constructing the uniform copies of a positive rational marginal. -/
namespace SmithMixed.Flag
open Price Finset Rank
noncomputable section

variable {I : Type} [Fintype I] (m : I → ℕ)

abbrev Fiber := Σ i, Fin (m i)
abbrev Select := ∀ n : Set.range m, Fin n.val

def level (i : I) : Set.range m := ⟨m i,i,rfl⟩
def selectAt (s : Select m) (i : I) : Fiber m := ⟨i,s (level m i)⟩
def copyId (x : Fiber m) : ℝ := Nat.pair (m x.1) x.2.val

omit [Fintype I] in
theorem copy_eq (s : Select m) (i j : I) :
    copyId m (selectAt m s i) = copyId m (selectAt m s j) ↔ m i = m j := by
  simp only [copyId,selectAt,Nat.cast_inj,Nat.pair_eq_pair]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  exact congrArg (fun n => (s n).val) (show level m i = level m j from Subtype.ext h)

omit [Fintype I] in
theorem copy_whole (s : Select m) (i : I) (x : Fiber m)
    (h : copyId m x = copyId m (selectAt m s i)) :
    selectAt m s x.1 = x := by
  simp only [copyId,selectAt,Nat.cast_inj,Nat.pair_eq_pair] at h
  refine Sigma.ext rfl ?_
  apply heq_of_eq
  exact Fin.ext ((congrArg (fun n => (s n).val)
    (show level m x.1 = level m i from Subtype.ext h.1)).trans h.2.symm)

omit [Fintype I] in
theorem copy_cover (hp : ∀ i, 0 < m i) (x : Fiber m) :
    ∃ s : Select m, selectAt m s x.1 = x := by
  have hn (n : Set.range m) : 0 < n.val := by
    obtain ⟨i,hi⟩ := n.property
    rw [← hi]
    exact hp i
  refine ⟨fun n => ⟨x.2.val % n.val,Nat.mod_lt _ (hn n)⟩,Sigma.ext rfl ?_⟩
  exact heq_of_eq (Fin.ext (Nat.mod_eq_of_lt x.2.isLt))

theorem uniform_copies {p : Law I} {D : ℕ} (hm : ∀ i, 0 < m i) (hd : 0 < D)
    (hw : ∀ i, (m i : ℝ) = D * p.w i) (hs : ∑ i, m i = D)
    (he : ∀ i j, m i = m j ↔ p.w i = p.w j) :
    ∃ (Y S : Type) (_ : Fintype Y) (_ : Fintype S) (q : Law Y),
      (∀ i j, q.w i = q.w j) ∧ Nonempty (Copies p q S) := by
  classical
  have hc : Fintype.card (Fiber m) = D := by
    simp only [Fiber,Fintype.card_sigma,Fintype.card_fin,hs]
  let : Nonempty (Fiber m) := Fintype.card_pos_iff.mp (hc.symm ▸ hd)
  let : ∀ n : Set.range m, NeZero n.val := by
    intro n
    obtain ⟨i,hi⟩ := n.property
    exact ⟨by rw [← hi]; exact (hm i).ne'⟩
  refine ⟨Fiber m,Select m,inferInstance,inferInstance,uniform _,fun _ _ => rfl,
    ⟨⟨Sigma.fst,selectAt m,copyId m,uniform _,fun _ _ => rfl,
      fun s i j => (copy_eq m s i j).trans (he i j),copy_whole m,copy_cover m hm,?_⟩⟩⟩
  intro z
  let : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
  have hp (i : I) :
      (uniform (Select m)).mean (fun s => z (selectAt m s i)) =
      (uniform (Fin (m i))).mean (fun k => z ⟨i,k⟩) := by
    have hu := uniform_marginal (D := fun n : Set.range m => Fin n.val)
      (Equiv.refl (Select m)) (true,level m i)
    exact (Law.mean_map (uniform (Select m)) (fun s => s (level m i))
      (fun k => z ⟨i,k⟩)).symm.trans (congrArg (fun v => v.mean (fun k => z ⟨i,k⟩)) hu)
  have heq : (uniform (Select m)).mean (fun s => p.mean (z ∘ selectAt m s)) =
      ∑ i, p.w i * (uniform (Select m)).mean (fun s => z (selectAt m s i)) := by
    simp only [Law.mean,Function.comp_apply,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [heq]
  simp only [hp]
  simp only [Law.mean,Fintype.sum_sigma,uniform,Fintype.card_fin,hc,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  have hd' : (D : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hm' : (m i : ℝ) ≠ 0 := by exact_mod_cast (hm i).ne'
  field_simp
  rw [hw]
  ring

#print axioms uniform_copies
end
end SmithMixed.Flag
