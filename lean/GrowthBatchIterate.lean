import GrowthBatchStep
import GrowthBatchInternal

/-! A finite equal-block asymptotic sum inequality with simultaneous
product and growth bounds. The recursion loses at most one factor of m
per level on the product count and no factor at all on growth. -/
namespace GrowthBatch
open Matrix Finset GrowthShared
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type} [RCLike 𝕜] {m n r : ℕ} {g : ℝ}

theorem trivial_formula (𝕜 : Type) [RCLike 𝕜] : Feasible 𝕜 1 1 1 := by
  let x : Row 𝕜 (Fin 1 × Fin 1) := GrowthGadget.basis (0,0)
  let v : Fin 1 → MM 𝕜 (Fin 1) (Fin 1) (Fin 1) := fun _ => ⟨x,x,x⟩
  refine ⟨v,?_,?_⟩
  · intro a b c
    have hh (t : Fin 1 × Fin 1) : t = (0,0) := Subsingleton.elim _ _
    rw [hh a,hh b,hh c,value_apply]
    simp [v,x,matrix,GrowthGadget.basis]
  · simp [v,growth,mass,x,GrowthGadget.basis_unit]

theorem next_width (hm : 1 < m) (hr : m < r) (j : ℕ) (hj : 0 < j) :
    ∃ p, j < p ∧ r^j ≤ m^p ∧ m^p ≤ m*r^j := by
  have he : ∃ t : ℕ, r^j ≤ m^t :=
    ⟨r^j,Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hm _)⟩
  let p := Nat.find he
  have hs : r^j ≤ m^p := Nat.find_spec he
  have hlt : j < p := by
    by_contra! h
    exact (not_lt.mpr (hs.trans (Nat.pow_le_pow_right (by omega) h)))
      (Nat.pow_lt_pow_left hr hj.ne')
  have hp : p-1 < p := by omega
  have ht : m^(p-1) < r^j := lt_of_not_ge (Nat.find_min he hp)
  exact ⟨p,hlt,hs,by
    calc
      _ = m * m^(p-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
      _ ≤ _ := Nat.mul_le_mul_left _ ht.le⟩

/-- At each depth the side exponent L grows at least quadratically.
The rank overhead has an exponent only linear in the depth. -/
def Simultaneous (𝕜 : Type) [RCLike 𝕜] (n m r : ℕ) (g : ℝ) : Prop :=
  ∀ k : ℕ, ∃ j L : ℕ, k+1 ≤ j ∧ (k+1)*(k+2) ≤ 2*L ∧
    r^j * m^L ≤ r^L * m^(k+1) ∧ Feasible 𝕜 (n^L) (r^j) ((g/m)^L)

theorem Parallel.iterate (h : Parallel 𝕜 n m r g) (hm : 1 < m) (hr : m < r) :
    Simultaneous 𝕜 n m r g := by
  intro k
  induction k with
  | zero =>
    refine ⟨1,1,by omega,by omega,by simp,?_⟩
    simpa using h.step (trivial_formula 𝕜) (by omega) hm.le
  | succ k ih =>
    obtain ⟨j,L,hj,hL,hprice,hout⟩ := ih
    obtain ⟨p,hp,hlo,hhi⟩ := next_width hm hr j (by omega)
    refine ⟨p,L+p,by omega,by nlinarith,?_,?_⟩
    · calc
        _ = r^p * m^L * m^p := by rw [pow_add,mul_assoc]
        _ ≤ r^p * m^L * (m*r^j) := Nat.mul_le_mul_left _ hhi
        _ = r^p * (r^j*m^L) * m := by ring
        _ ≤ r^p * (r^L*m^(k+1)) * m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hprice)
        _ = _ := by rw [pow_add,pow_succ m (k+1)]; ring
    · have he := (h.power p (by omega)).step hout (by positivity) hlo
      rw [Nat.cast_pow] at he
      rw [pow_add,mul_comm (n^L),pow_add]
      convert he using 1
      rw [div_pow,div_pow]; ring

/-- Equal rectangular direct sums. The square side in the output is a
power of |I||J||K|. No independence of terms within w is assumed. -/
theorem rectangular {α I J K ρ : Type} [Fintype α] [Fintype I] [Fintype J] [Fintype K]
    [Fintype ρ] [DecidableEq α] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (w : ρ → Many 𝕜 α I J K) (hw : Independent w)
    (hm : 1 < Fintype.card α) (hr : Fintype.card α < Fintype.card ρ) :
    Simultaneous 𝕜 (Fintype.card I * Fintype.card J * Fintype.card K)
      ((Fintype.card α)^3) ((Fintype.card ρ)^3) ((growth w)^3) := by
  have he := parallel (cube w) hw.cube
    (show Fintype.card (Box I J K) = _ from rfl)
    (show Fintype.card (Cube α) = _ from rfl) (show Fintype.card (Cube ρ) = _ from rfl)
    (cost_cube w).le
  simp only [Box,Cube,Fintype.card_prod] at he
  rw [← mul_assoc,← mul_assoc (Fintype.card α),← mul_assoc (Fintype.card ρ)] at he
  rw [show (Fintype.card α)^3 = Fintype.card α * Fintype.card α * Fintype.card α by ring,
      show (Fintype.card ρ)^3 = Fintype.card ρ * Fintype.card ρ * Fintype.card ρ by ring] at *
  apply he.iterate
  · nlinarith [Nat.pow_lt_pow_left hm (show (3:ℕ) ≠ 0 by decide)]
  · nlinarith [Nat.pow_lt_pow_left hr (show (3:ℕ) ≠ 0 by decide)]

theorem full_recomposition {α ι I J K ρ : Type} [Fintype α] [Fintype ι]
    [Fintype I] [Fintype J] [Fintype K] [Fintype ρ] [DecidableEq α] [DecidableEq ι]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (w : ρ → GrowthInternal.AtomMM α ι I J K)
    (hw : value w = value GrowthInternal.elementary)
    (hm : 1 < Fintype.card α) (hr : Fintype.card α < Fintype.card ρ) :
    Simultaneous ℂ (Fintype.card I * Fintype.card J * (Fintype.card ι * Fintype.card K))
      ((Fintype.card α)^3) ((Fintype.card ρ)^3) ((growth w)^3) := by
  have he := rectangular (collect ∘ w) (collected w hw) hm hr
  rwa [Fintype.card_prod,cost_collect] at he

#print axioms Parallel.iterate
#print axioms rectangular
#print axioms full_recomposition
end
end GrowthBatch
