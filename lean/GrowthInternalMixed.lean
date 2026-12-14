import GrowthInternalRank

/-! The mixed-interpolation OpenAI obstruction with arbitrary, possibly
entangled, internal matrix multiplication coefficient rows. -/
namespace GrowthInternal
open Matrix Finset GrowthShared GrowthRoute
open GrowthRoute.Mixed (Label Phase main kernel kernel_diag kernel_rank probe covered coeff_test)
open GrowthRoute.Digits (Coord Free radix rot_le)
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {q d b : ℕ} [NeZero d] [NeZero b]
  {τ β ρ I J K : Type} [Fintype τ] [Fintype β] [Fintype ρ] [Fintype I] [Fintype J] [Fintype K]

abbrev Output (q b : ℕ) (I J K : Type) := AtomMM (Label q b) (Label q b) I J K

abbrev volume (I J K : Type) [Fintype I] [Fintype J] [Fintype K] : ℝ :=
  Fintype.card (I × J × K)

/-- Each batch has its own arbitrary complex weights and evaluation points. -/
def target (z : τ → Phase q) (s g : τ → ℂ) (h : Label q b)
    (p : Label q b × Label q b × Label q b) : ℂ :=
  ∑ t, g t * Direct.coeff (z t) (s t) h p

/-- Only the matched cyclic coefficients enter this residual. All
other coefficients of the output formula may be arbitrary. -/
def residual (z : τ → Phase q) (s g : τ → ℂ) (w : ρ → Output q b I J K) :
    Error (Label q b) (Label q b) (I × J × K) :=
  fun h => Matrix.of fun j p =>
    target z s g h (j,p.1,p.2.1) - cyclic w h (j,p.1,p.2.1) p.2.2

/-- Sum of Frobenius norms over all matched labels in this batch. -/
def discrepancy (z : τ → Phase q) (s g : τ → ℂ) (w : ρ → Output q b I J K) : ℝ :=
  ∑ h, ‖residual z s g w h‖

omit [NeZero b] in
theorem discrepancy_nonneg (z : τ → Phase q) (s g : τ → ℂ) (w : ρ → Output q b I J K) :
    0 ≤ discrepancy z s g w := sum_nonneg fun _ _ => norm_nonneg _

omit [NeZero b] in
theorem exact_discrepancy (z : τ → Phase q) (s g : τ → ℂ) (w : ρ → Output q b I J K)
    (hv : ∀ h p a, cyclic w h p a = target z s g h p) :
    discrepancy z s g w = 0 := by
  have he (h) : residual z s g w h = 0 := by
    ext j p
    simp [residual,hv]
  simp [discrepancy,he]

theorem one_rank (hb : 100*((q:ℤ)+1)^2 * radix q d ≤ b)
    (z : τ → Phase q) (hz : ∀ t l, ‖main (z t) l‖ = 1)
    (s g : τ → ℂ) (w : ρ → Output q b I J K) :
    (d:ℝ)^(5*q) * (volume I J K)^2 * ‖∑ t, g t‖^2 ≤
      ((q:ℝ)+1)*(kernel d z g).rank*(growth w +
        Real.sqrt ((d:ℝ)^q * volume I J K) * discrepancy z s g w)^2 := by
  have he := robust_match (probe hb) covered ((kernel d z g).rank : ℝ) (by positivity)
    _ (norm_nonneg _) (kernel d z g) le_rfl (kernel_diag z hz g) w
    (residual z s g w)
  have hu : ∀ c a x y, y ∈ Mixed.fullMask c x → ∀ u r,
      ‖kernel d z g x y‖ ≤ ‖cyclic w (Mixed.lab c a) (Mixed.pt c a x y u) r‖ +
      ‖residual z s g w (Mixed.lab c a) (Mixed.jword c a x y)
        (Mixed.iword c a x y u,Mixed.kword c a x y u,r)‖ := by
    intro c a x y hy u r
    let h := Mixed.lab (b:=b) c a
    let p := Mixed.pt (b:=b) c a x y u
    have hh : ‖kernel d z g x y‖ ≤ ‖target z s g h p‖ := by
      rw [target,kernel,submatrix_apply,Direct.mix_entry,norm_mul]
      simp only [h,p,coeff_test hb c a x y hy u _ (hz _) _,Function.comp_apply]
      exact mul_le_of_le_one_left (norm_nonneg _) (rot_le _)
    apply hh.trans
    exact (le_of_eq (congrArg norm (add_sub_cancel (cyclic w h p r)
      (target z s g h p)).symm)).trans (norm_add_le _ _)
  have ht := he hu
  simp only [factor,Free,Coord,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one] at ht
  change _ ≤ _ * (growth w + _ * (∑ h, ‖residual z s g w h‖))^2
  unfold volume
  convert ht using 1
  ring

theorem one (hb : 100*((q:ℤ)+1)^2 * radix q d ≤ b)
    (z : τ → Phase q) (hz : ∀ t l, ‖main (z t) l‖ = 1)
    (s g : τ → ℂ) (w : ρ → Output q b I J K) :
    (d:ℝ)^(5*q) * (volume I J K)^2 * ‖∑ t, g t‖^2 ≤
      ((q:ℝ)+1)*Fintype.card τ*(growth w +
        Real.sqrt ((d:ℝ)^q * volume I J K) * discrepancy z s g w)^2 := by
  refine (one_rank hb z hz s g w).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (kernel_rank z g)) (by positivity)) (sq_nonneg _)

/-- No normalization, exactness or size bound on the weights is required.
The price is scaled by the absolute value of their total. -/
theorem stable (hb : 100*((q:ℤ)+1)^2 * radix q d ≤ b)
    (z : β → τ → Phase q) (hz : ∀ i t l, ‖main (z i t) l‖ = 1)
    (s g : β → τ → ℂ) (w : β → ρ → Output q b I J K) :
    (d:ℝ)^(5*q) * (volume I J K)^2 * ‖∑ i, ∑ t, g i t‖^2 ≤
      ((q:ℝ)+1)*Fintype.card τ*((∑ i, growth (w i)) +
        Real.sqrt ((d:ℝ)^q * volume I J K) * ∑ i, discrepancy (z i) (s i) (g i) (w i))^2 := by
  have he := sum_squared (a := (d:ℝ)^(5*q) * (volume I J K)^2)
    (b := ((q:ℝ)+1)*Fintype.card τ) (by positivity) (by positivity)
    (fun i => ‖∑ t, g i t‖) (fun i => growth (w i) +
      Real.sqrt ((d:ℝ)^q * volume I J K) * discrepancy (z i) (s i) (g i) (w i))
    (fun i => add_nonneg (sum_nonneg fun _ _ => by unfold mass; positivity)
      (mul_nonneg (Real.sqrt_nonneg _) (discrepancy_nonneg _ _ _ _)))
    (fun i => one hb _ (hz i) (s i) _ _)
  rw [sum_add_distrib,← mul_sum] at he
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le univ (fun i => ∑ t, g i t)) 2) (by positivity)).trans he

/-- A lower bound including a weighted Frobenius residual. -/
theorem robust (hb : 100*((q:ℤ)+1)^2 * radix q d ≤ b)
    (z : β → τ → Phase q) (hz : ∀ i t l, ‖main (z i t) l‖ = 1)
    (s g : β → τ → ℂ) (hm : ∑ i, ∑ t, g i t = 1) (w : β → ρ → Output q b I J K) :
    (d:ℝ)^(5*q) * (volume I J K)^2 ≤
      ((q:ℝ)+1)*Fintype.card τ*((∑ i, growth (w i)) +
        Real.sqrt ((d:ℝ)^q * volume I J K) * ∑ i, discrepancy (z i) (s i) (g i) (w i))^2 := by
  simpa only [hm,norm_one,one_pow,mul_one] using stable hb z hz s g w

/-- Mixed-interpolation lower bound for exact cyclic entries. No
factorization between external and internal coordinates is imposed. -/
theorem openai (hb : 100*((q:ℤ)+1)^2 * radix q d ≤ b)
    (z : β → τ → Phase q) (hz : ∀ i t l, ‖main (z i t) l‖ = 1)
    (s g : β → τ → ℂ) (hm : ∑ i, ∑ t, g i t = 1) (w : β → ρ → Output q b I J K)
    (hv : ∀ i h p a, cyclic (w i) h p a = target (z i) (s i) (g i) h p) :
    (d:ℝ)^(5*q) * (volume I J K)^2 ≤
      ((q:ℝ)+1)*Fintype.card τ*(∑ i, growth (w i))^2 := by
  have he (i) := exact_discrepancy _ _ _ _ (hv i)
  simpa only [he,sum_const_zero,mul_zero,add_zero] using robust hb z hz s g hm w

/-- For square internal multiplication the growth penalty has a
multiplicative n³ factor, appearing squared in the inequality. -/
theorem square (hb : 100*((q:ℤ)+1)^2 * radix q d ≤ b)
    (z : β → τ → Phase q) (hz : ∀ i t l, ‖main (z i t) l‖ = 1)
    (s g : β → τ → ℂ) (hm : ∑ i, ∑ t, g i t = 1) (w : β → ρ → Output q b I I I)
    (hv : ∀ i h p a, cyclic (w i) h p a = target (z i) (s i) (g i) h p) :
    (d:ℝ)^(5*q) * ((Fintype.card I : ℝ)^3)^2 ≤
      ((q:ℝ)+1)*Fintype.card τ*(∑ i, growth (w i))^2 := by
  have he : volume I I I = (Fintype.card I : ℝ)^3 := by
    simp only [volume,Fintype.card_prod,Nat.cast_mul]
    ring
  rw [← he]
  exact openai hb z hz s g hm w hv

#print axioms robust
#print axioms openai
#print axioms square
end
end GrowthInternal
