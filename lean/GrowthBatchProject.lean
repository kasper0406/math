import GrowthBatchBalance

/-! A common choice of two sign families and one translation gives
the averaged price bound for all the inner products together. -/
namespace GrowthBatch
open Matrix Finset GrowthShared
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {α I J K A B C ρ 𝕜 : Type} [RCLike 𝕜] [Fintype α] [DecidableEq α] [AddGroup α]
  [Fintype I] [Fintype J] [Fintype K] [Fintype A] [Fintype B] [Fintype C] [Fintype ρ]

abbrev Inner (𝕜 α I J K : Type) := Atom 𝕜 (α × I) (α × J) (α × K)
abbrev Draw (α : Type) := α × Sign α × Sign α

def pieces (x : Row 𝕜 (α × I)) (u : α → Row 𝕜 A) (a i : α) : Row 𝕜 (I × A) :=
  Matrix.of fun _ j => x () (i,j.1) * u (a+i) () j.2

def joined (w : Inner 𝕜 α I J K) (u : α → Atom 𝕜 A B C) (a : Draw α) :
    Atom 𝕜 (I × A) (J × B) (K × C) :=
  ⟨signed a.2.1 (pieces w.x (fun i => (u i).x) a.1),
   signed a.2.2 (pieces w.y (fun i => (u i).y) a.1),
   signed (xorWith a.2.1 a.2.2) (pieces w.z (fun i => (u i).z) a.1)⟩

omit [DecidableEq α] in
theorem pieces_cubic (x : Row 𝕜 (α × I)) (u : α → Row 𝕜 A) (s : α → ℝ)
    (hu : ∀ i, ‖u i‖ = s i) (hs : ∀ i, 0 ≤ s i) :
    ∑ a, (rms (pieces x u a))^3 ≤ ‖x‖^3 * ∑ a, (s a)^3 := by
  let p (i : α) := ∑ j, ‖x () (i,j)‖^2
  have hp (i) : 0 ≤ p i := sum_nonneg fun _ _ => sq_nonneg _
  have hx : ∑ i, p i = ‖x‖^2 := by simp [GrowthAlignment.rowSquare,p,Fintype.sum_prod_type]
  refine shifts p s (fun a => rms (pieces x u a)) hp hs (fun _ => Real.sqrt_nonneg _) _ (norm_nonneg _) hx ?_
  intro a
  rw [rms, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  refine sum_congr rfl fun i _ => ?_
  rw [← hu]
  simp only [p,GrowthAlignment.rowSquare,pieces,Fintype.sum_prod_type,Matrix.of_apply,
    Fintype.sum_unique,norm_mul,mul_pow,← mul_sum,← sum_mul]

omit [DecidableEq α] in
theorem shifted (w : Inner 𝕜 α I J K) (u : α → Atom 𝕜 A B C) (s : α → ℝ)
    (hu : ∀ i, EqualNorm (u i) (s i)) (hs : ∀ i, 0 ≤ s i) :
    (∑ a, rms (pieces w.x (fun i => (u i).x) a) *
      (rms (pieces w.y (fun i => (u i).y) a) * rms (pieces w.z (fun i => (u i).z) a))) ≤
        mass w * ∑ i, (s i)^3 :=
  product _ _ _ (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (fun _ => Real.sqrt_nonneg _) _ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (pieces_cubic _ _ _ (fun i => (hu i).1) hs)
    (pieces_cubic _ _ _ (fun i => (hu i).2.1) hs)
    (pieces_cubic _ _ _ (fun i => (hu i).2.2) hs)

theorem sample_bound (w : Inner 𝕜 α I J K) (u : α → Atom 𝕜 A B C) (s : α → ℝ)
    (hu : ∀ i, EqualNorm (u i) (s i)) (hs : ∀ i, 0 ≤ s i) :
    ∑ a, mass (joined w u a) ≤
      (Fintype.card (Sign α) : ℝ)^2 * (mass w * ∑ i, (s i)^3) := by
  rw [Fintype.sum_prod_type]
  apply le_trans _ (mul_le_mul_of_nonneg_left (shifted w u s hu hs) (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  simpa only [mass,joined] using signs (pieces w.x (fun i => (u i).x) a)
    (pieces w.y (fun i => (u i).y) a) (pieces w.z (fun i => (u i).z) a)

/-- All labels use the same draw. -/
theorem pick (w : ρ → Inner 𝕜 α I J K) (u : α → Atom 𝕜 A B C) (s : α → ℝ)
    (hu : ∀ i, EqualNorm (u i) (s i)) (hs : ∀ i, 0 ≤ s i) :
    ∃ a : Draw α, (Fintype.card α : ℝ) * growth (fun t => joined (w t) u a) ≤
      growth w * ∑ i, (s i)^3 := by
  have hh : ∑ a, growth (fun t => joined (w t) u a) ≤
      (Fintype.card (Sign α) : ℝ)^2 * (growth w * ∑ i, (s i)^3) := by
    unfold growth
    rw [sum_comm,sum_mul,mul_sum]
    exact sum_le_sum fun t _ => sample_bound (w t) u s hu hs
  have hcard : (Fintype.card (Draw α) : ℝ) =
      (Fintype.card α : ℝ) * (Fintype.card (Sign α) : ℝ)^2 := by
    simp only [Draw,Fintype.card_prod,Nat.cast_mul,sq]
  have hw : (∑ a, (Fintype.card α : ℝ) * growth (fun t => joined (w t) u a)) ≤
      ∑ _ : Draw α, (growth w * ∑ i, (s i)^3) := by
    rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul,hcard,mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty hw
  exact ⟨a,ha⟩
#print axioms pick
end
end GrowthBatch
