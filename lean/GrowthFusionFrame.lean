import GrowthSharedTrade

/-! A dual bound for arbitrary decompositions of a recombined
Fourier batch. Throughout, the character table is unnormalised. -/
namespace GrowthFusion
open Matrix Finset GrowthShared
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 G I J K ρ : Type} [RCLike 𝕜] [Fintype G] [DecidableEq G]
  [Fintype I] [Fintype J] [Fintype K] [Fintype ρ]

structure Frame (χ : G → G → 𝕜) : Prop where
  unit : ∀ r x, ‖χ r x‖ = 1
  columns : ∀ x y, ∑ r, χ r x * (starRingEnd 𝕜) (χ r y) =
    if x = y then (Fintype.card G : 𝕜) else 0
  rows : ∀ r s, ∑ x, χ r x * (starRingEnd 𝕜) (χ s x) =
    if r = s then (Fintype.card G : 𝕜) else 0

def eval (χ : G → G → 𝕜) (X : I → G) (f : I → 𝕜) (r : G) :=
  ∑ i, χ r (X i) * f i

theorem square {χ : G → G → 𝕜} (X : I → G) (f : I → 𝕜)
    (hx : Function.Injective X)
    (ho : ∀ x y, ∑ r, χ r x * (starRingEnd 𝕜) (χ r y) =
      if x = y then (Fintype.card G : 𝕜) else 0) :
    (∑ r, ‖eval χ X f r‖^2) = (Fintype.card G : ℝ) * ∑ i, ‖f i‖^2 := by
  classical
  have he (r : G) :
      ((‖eval χ X f r‖^2 : ℝ) : 𝕜) =
      ∑ i, ∑ j, (χ r (X i) * (starRingEnd 𝕜) (χ r (X j))) *
        (f i * (starRingEnd 𝕜) (f j)) := by
    unfold eval
    rw [RCLike.ofReal_pow,← RCLike.mul_conj,map_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [map_mul]; ring
  apply RCLike.ofReal_injective (K:=𝕜)
  rw [RCLike.ofReal_sum,RCLike.ofReal_mul,RCLike.ofReal_sum]
  simp only [he]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← sum_mul,ho,hx.eq_iff,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [RCLike.mul_conj,RCLike.ofReal_pow,RCLike.ofReal_natCast]

omit [DecidableEq G] [Fintype G] in
theorem single {χ : G → G → 𝕜} (X : I → G) (f : I → 𝕜) (r : G)
    (hu : ∀ r x, ‖χ r x‖ = 1) :
    ‖eval χ X f r‖^2 ≤ (Fintype.card I : ℝ) * ∑ i, ‖f i‖^2 := by
  have hh : ‖eval χ X f r‖ ≤ ∑ i, (1:ℝ) * ‖f i‖ := by
    unfold eval
    apply (norm_sum_le _ _).trans
    simp [norm_mul, hu]
  apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
  simpa only [one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => ‖f i‖)

variable {χ : G → G → 𝕜}

def against (χ : G → G → 𝕜) (X : I → G) (Y : J → G) (Z : K → G)
    (u : Atom 𝕜 I J K) (r : G) :=
  eval χ X (fun i => (starRingEnd 𝕜) (u.x () i)) r *
    (eval χ Y (fun i => (starRingEnd 𝕜) (u.y () i)) r *
      eval χ Z (fun i => (starRingEnd 𝕜) (u.z () i)) r)

theorem Frame.dual (hc : Frame χ) (X : I → G) (Y : J → G) (Z : K → G)
    (hx : Function.Injective X) (hy : Function.Injective Y) (u : Atom 𝕜 I J K) :
    ∑ r, ‖against χ X Y Z u r‖ ≤
      (Fintype.card G : ℝ) * Real.sqrt (Fintype.card K) * mass u := by
  let f {A : Type} [Fintype A] (T : A → G) (x : Row 𝕜 A) (r : G) :=
    ‖eval χ T (fun i => (starRingEnd 𝕜) (x () i)) r‖
  have hs {A : Type} [Fintype A] (T : A → G) (x : Row 𝕜 A) (ht : Function.Injective T) :
      ∑ r, f T x r ^ 2 = (Fintype.card G : ℝ) * ‖x‖^2 := by
    simp only [f,square T _ ht hc.columns,RCLike.norm_conj,row_sq]
  have hz (r : G) : f Z u.z r ≤ Real.sqrt (Fintype.card K) * ‖u.z‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    simpa only [RCLike.norm_conj,row_sq] using
      single Z (fun i => (starRingEnd 𝕜) (u.z () i)) r hc.unit
  have hxy : ∑ r, f X u.x r * f Y u.y r ≤ (Fintype.card G : ℝ) * ‖u.x‖ * ‖u.y‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    apply (sum_mul_sq_le_sq_mul_sq univ (f X u.x) (f Y u.y)).trans
    rw [hs _ _ hx,hs _ _ hy]
    exact le_of_eq (by ring)
  calc
    _ ≤ (∑ r, f X u.x r * f Y u.y r) * (Real.sqrt (Fintype.card K) * ‖u.z‖) := by
      rw [sum_mul]
      refine sum_le_sum fun r _ => ?_
      simp only [against,norm_mul ]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hz r) (by unfold f; positivity : 0 ≤ f X u.x r * f Y u.y r)
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right hxy (by positivity : 0 ≤ Real.sqrt (Fintype.card K) * ‖u.z‖)).trans
      exact le_of_eq (by unfold mass; ring)

#print axioms Frame.dual
end
end GrowthFusion
