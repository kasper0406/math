import GrowthBatchSquare

/-! Simultaneous rank and coefficient-growth budgets, including exact
tensor powers and zero padding. -/
namespace GrowthBatch
open Matrix Finset GrowthShared
open scoped Matrix.Norms.Frobenius
noncomputable section

def Feasible (𝕜 : Type) [RCLike 𝕜] (n r : ℕ) (g : ℝ) : Prop :=
  ∃ v : Fin r → MM 𝕜 (Fin n) (Fin n) (Fin n), Correct v ∧ growth v ≤ g

def Parallel (𝕜 : Type) [RCLike 𝕜] (n m r : ℕ) (g : ℝ) : Prop :=
  ∃ v : Fin r → Many 𝕜 (Fin m) (Fin n) (Fin n) (Fin n), Independent v ∧ growth v ≤ g

variable {α I ρ 𝕜 : Type} [RCLike 𝕜] [Fintype α] [DecidableEq α]
  [Fintype I] [DecidableEq I] [Fintype ρ] {n m r l t p : ℕ} {g h : ℝ}

theorem feasible (u : ρ → MM 𝕜 I I I) (hu : Correct u) (hn : Fintype.card I = n)
    (hr : Fintype.card ρ = r) (hg : growth u ≤ g) : Feasible 𝕜 n r g := by
  let e : Fin n ≃ I := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hn])
  let a : Fin r ≃ ρ := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hr])
  let f := e.prodCongr e
  let v : Fin r → MM 𝕜 (Fin n) (Fin n) (Fin n) := fun j =>
    ⟨along f (u (a j)).x,along f (u (a j)).y,along f (u (a j)).z⟩
  refine ⟨v,?_,?_⟩
  · intro x y z
    have he : value v ((),(),()) (x,y,z) = value u ((),(),()) (f x,f y,f z) := by
      rw [value_apply,value_apply]
      exact Equiv.sum_comp a (fun i => (u i).x () (f x) * ((u i).y () (f y) * (u i).z () (f z)))
    rw [he,hu]
    simp [f,matrix]
  · have he : growth v = growth u := by
      simp only [growth,v,mass,norm_along]
      exact Equiv.sum_comp a (fun i => mass (u i))
    rwa [he]

theorem parallel (u : ρ → Many 𝕜 α I I I) (hu : Independent u)
    (hn : Fintype.card I = n) (hm : Fintype.card α = m) (hr : Fintype.card ρ = r)
    (hg : growth u ≤ g) : Parallel 𝕜 n m r g := by
  let e : Fin n ≃ I := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hn])
  let b : Fin m ≃ α := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hm])
  let a : Fin r ≃ ρ := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hr])
  let v := rename b e e e ∘ u
  have he : Independent v := hu.rename b e e e
  refine ⟨v ∘ a,?_,?_⟩
  · intro i j k x y z
    have hh : value (v ∘ a) = value v := Equiv.sum_comp a (fun t => tensor (v t))
    rw [hh]
    exact he i j k x y z
  · have hh : growth (v ∘ a) = growth v := Equiv.sum_comp a (fun t => mass (v t))
    rw [hh,show v = _ from rfl,cost_rename]
    exact hg

theorem Feasible.pad (hu : Feasible 𝕜 n r g) (hr : r ≤ p) : Feasible 𝕜 n p g := by
  obtain ⟨u,hu,hg⟩ := hu
  let v : Fin r ⊕ Fin (p-r) → MM 𝕜 (Fin n) (Fin n) (Fin n) :=
    Sum.elim u (fun _ => ⟨0,0,0⟩)
  apply feasible v _ (Fintype.card_fin _) (by simp; omega)
  · simpa [growth,v,Fintype.sum_sum_type,mass] using hg
  · intro x y z
    rw [← hu,value_apply,value_apply,Fintype.sum_sum_type]
    simp [v]

theorem Parallel.mul (hu : Parallel 𝕜 n m r g) (hv : Parallel 𝕜 l t p h) :
    Parallel 𝕜 (n*l) (m*t) (r*p) (g*h) := by
  obtain ⟨u,hu,hg⟩ := hu
  obtain ⟨v,hv,hh⟩ := hv
  apply parallel (fuse u v) (hu.fuse hv) (by simp) (by simp) (by simp)
  rw [cost_fuse]
  exact mul_le_mul hg hh (sum_nonneg fun _ _ => by unfold mass; positivity)
    (le_trans (sum_nonneg fun _ _ => by unfold mass; positivity) hg)

theorem Parallel.power (hu : Parallel 𝕜 n m r g) (k : ℕ) (hk : 0 < k) :
    Parallel 𝕜 (n^k) (m^k) (r^k) (g^k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · simpa [h] using hu
    simpa only [pow_succ] using (ih (by omega)).mul hu

theorem Parallel.step (hu : Parallel 𝕜 n m r g) (hv : Feasible 𝕜 l p h)
    (hm : 0 < m) (hp : p ≤ m) : Feasible 𝕜 (n*l) r (g*h/m) := by
  obtain ⟨u,hu,hg⟩ := hu
  obtain ⟨v,hv,hh⟩ := hv.pad hp
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨w,hw,hc⟩ := composeMM u hu v hv
  rw [Fintype.card_fin,mul_comm (m:ℝ)] at hc
  apply feasible w hw (by simp) (by simp)
  exact (le_div_iff₀ (by positivity)).mpr (hc.trans (mul_le_mul hg hh
    (sum_nonneg fun _ _ => by unfold mass; positivity)
    (le_trans (sum_nonneg fun _ _ => by unfold mass; positivity) hg)))

#print axioms Parallel.step
#print axioms Parallel.power
end
end GrowthBatch
