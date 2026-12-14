import GrowthProjection
import GrowthSpan

/-!
Cost of separating a shared first leg into independent blocks with
a retained dot product. All norms are Frobenius norms. The index types
σ, ι and τ represent labels, dot coordinates and effective source copies.
-/
namespace GrowthGadget
open Matrix Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {σ ι τ : Type*}
  [Fintype σ] [Fintype ι] [DecidableEq ι] [Fintype τ]

omit [DecidableEq ι] in
private theorem column_fix (y : Matrix Unit ι 𝕜) (hy : y ≠ 0) :
    ∃ P : Matrix ι ι 𝕜, P * P = P ∧ P.trace = 1 ∧ P * yᴴ = yᴴ := by
  let u := (‖y‖ : 𝕜)⁻¹ • y
  have hn := norm_pos_iff.mpr hy
  have hu : ‖u‖ = 1 := by
    rw [show u = _ from rfl, norm_smul, norm_inv, RCLike.norm_ofReal,
      abs_of_nonneg hn.le, inv_mul_cancel₀ hn.ne']
  obtain ⟨_,hp,ht⟩ := GrowthAlignment.rowProjection u hu
  refine ⟨uᴴ*u,hp,ht,?_⟩
  have he : (‖y‖ : 𝕜) • u = y := by
    exact smul_inv_smul₀ (RCLike.ofReal_ne_zero.mpr hn.ne') _
  have hh : uᴴ*u*uᴴ = uᴴ := by rw [Matrix.mul_assoc, GrowthAligned.unitSquare u hu, Matrix.mul_one]
  have h := congrArg (fun M => (star (‖y‖ : 𝕜)) • M) hh
  change star (‖y‖ : 𝕜) • (uᴴ*u*uᴴ) = star (‖y‖ : 𝕜) • uᴴ at h
  rw [← Matrix.mul_smul, ← conjTranspose_smul, he] at h
  exact h

omit [DecidableEq ι] in
private theorem projection_estimate (Q : Matrix ι ι 𝕜) (hq : Qᴴ = Q)
    (hi : Q*Q = Q) (x : 𝕜) (y z : Matrix Unit ι 𝕜) :
    RCLike.re (Q * (x • (yᴴ * z))).trace ≤ ‖x‖ * (‖y‖ * ‖z‖) := by
  have hp : ‖Q * yᴴ‖ ≤ ‖y‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simpa only [Matrix.frobenius_norm_conjTranspose] using GrowthFrame.proj_contract Q hq hi yᴴ
  have ht (B : Matrix Unit Unit 𝕜) : ‖B.trace‖ = ‖B‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [Matrix.trace, GrowthAlignment.rowSquare]
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, trace_smul, smul_eq_mul, trace_mul_comm]
  apply (RCLike.re_le_norm _).trans
  rw [norm_mul, ht, mul_comm ‖y‖]
  exact mul_le_mul_of_nonneg_left ((Matrix.frobenius_norm_mul _ _).trans
    (mul_le_mul_of_nonneg_left hp (norm_nonneg _))) (norm_nonneg _)

/-- The weights of a rank-one resolution of the identity, even after
capping each at one, must total at least its dimension. -/
theorem clipped (x : τ → 𝕜) (y z : τ → Matrix Unit ι 𝕜)
    (he : ∑ r, x r • ((y r)ᴴ * z r) = 1) :
    (Fintype.card ι : ℝ) ≤ ∑ r, min 1 (‖x r‖ * (‖y r‖ * ‖z r‖)) := by
  classical
  let w := fun r => ‖x r‖ * (‖y r‖ * ‖z r‖)
  let J := univ.filter (fun r => 1 ≤ w r)
  have hy (r : J) : y r.val ≠ 0 := by
    have hr := (mem_filter.mp r.property).2
    intro hz
    simp [w,hz] at hr
    linarith
  choose P hp ht hf using fun r : J => column_fix (y r.val) (hy r)
  obtain ⟨H,ha,hi,hu,hd⟩ := GrowthSpan.projection P hp ht
  let Q := 1 - H
  have hqa : Qᴴ = Q := by simp [Q,ha]
  have hqi : Q*Q = Q := by
    rw [show Q = 1 - H from rfl, Matrix.sub_mul, Matrix.mul_sub H, Matrix.one_mul,
      Matrix.mul_one, hi, sub_self, sub_zero]
  have hkill (r : J) : Q * (y r.val)ᴴ = 0 := by
    rw [show Q = 1 - H from rfl, Matrix.sub_mul, Matrix.one_mul]
    conv_lhs => rhs; rhs; rw [← hf r]
    rw [← Matrix.mul_assoc, hu, hf, sub_self]
  let a := fun r => x r • ((y r)ᴴ * z r)
  have hsum : ∑ r, RCLike.re (Q * a r).trace = RCLike.re Q.trace := by
    rw [← map_sum, ← trace_sum, ← Matrix.mul_sum, show ∑ r, a r = 1 from he, Matrix.mul_one]
  have hs : ∑ r, ((if r ∈ J then (1:ℝ) else 0) + RCLike.re (Q * a r).trace)
      ≤ ∑ r, min 1 (w r) := by
    apply sum_le_sum
    intro r _
    by_cases hr : r ∈ J
    · rw [ite_eq_left hr, min_eq_left ((mem_filter.mp hr).2)]
      unfold a
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, show Q * (y r)ᴴ = 0 from hkill ⟨r,hr⟩]
      simp
    · have hlt : w r < 1 := lt_of_not_ge (fun h => hr (mem_filter.mpr ⟨mem_univ _,h⟩))
      rw [ite_eq_right hr, zero_add, min_eq_right hlt.le]
      exact projection_estimate Q hqa hqi (x r) (y r) (z r)
  rw [sum_add_distrib, hsum] at hs
  have hone : (∑ r, if r ∈ J then (1:ℝ) else 0) = Fintype.card J := by simp
  rw [hone] at hs
  apply le_trans _ hs
  simp only [Q, trace_sub, trace_one, map_sub, RCLike.natCast_re]
  linarith

/-- Hölder in a form requiring only Cauchy twice. A copy has a unit
budget of squared normalized label coefficients. -/
theorem aggregate {ω : Type*} [Fintype ω] (q c t : ω → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hc : ∀ i, 0 ≤ c i) (ht : ∀ i, 0 ≤ t i)
    (ht1 : ∀ i, t i ≤ 1) (htc : ∀ i, t i ≤ c i * q i) :
    (∑ i, t i)^3 ≤ (∑ i, c i)^2 * ∑ i, q i ^ 2 := by
  have h₁ : (∑ i, t i)^2 ≤ (∑ i, c i) * ∑ i, t i * q i := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hc i)
      (fun i _ => mul_nonneg (ht i) (hq i)) ?_
    intro i _
    rw [sq, ← mul_left_comm (t i)]
    exact mul_le_mul_of_nonneg_left (htc i) (ht i)
  have h₂ : (∑ i, t i * q i)^2 ≤ (∑ i, t i) * ∑ i, q i ^ 2 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => ht i)
      (fun i _ => sq_nonneg _) ?_
    intro i _
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [ht i,ht1 i]) (sq_nonneg _)
  have h0 := sum_nonneg (s := univ) (fun i _ => ht i)
  rcases h0.eq_or_lt with h|h
  · rw [← h, zero_pow (by decide : 3 ≠ 0)]
    positivity
  apply le_of_mul_le_mul_left _ h
  calc
    _ = ((∑ i, t i)^2)^2 := by ring
    _ ≤ ((∑ i, c i) * ∑ i, t i * q i)^2 := by gcongr
    _ = _ := mul_pow _ _ 2
    _ ≤ (∑ i, c i)^2 * ((∑ i, t i) * ∑ i, q i ^ 2) :=
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = _ := mul_left_comm _ _ _

def cost (x : τ → Matrix Unit σ 𝕜) (y z : τ → σ → Matrix Unit ι 𝕜) :=
  ∑ r, ∑ h, ‖x r‖ * (‖y r h‖ * ‖z r h‖)

/-- Every label must receive its own identity matrix. This condition
uses just the matched coefficients of a universal separation. -/
theorem bound (x : τ → Matrix Unit σ 𝕜) (y z : τ → σ → Matrix Unit ι 𝕜)
    (he : ∀ h, ∑ r, x r () h • ((y r h)ᴴ * z r h) = 1) :
    ((Fintype.card σ : ℝ) * Fintype.card ι)^3 ≤
      cost x y z ^ 2 * Fintype.card τ := by
  let q := fun i : τ × σ => ‖x i.1 () i.2‖ / ‖x i.1‖
  let t := fun i : τ × σ => min 1 (‖x i.1 () i.2‖ * (‖y i.1 i.2‖ * ‖z i.1 i.2‖))
  let c := fun i : τ × σ => ‖x i.1‖ * (‖y i.1 i.2‖ * ‖z i.1 i.2‖)
  have hq : ∑ i, q i ^ 2 ≤ (Fintype.card τ : ℝ) := by
    rw [Fintype.sum_prod_type, ← show (∑ _ : τ, (1:ℝ)) = Fintype.card τ by simp]
    apply sum_le_sum
    intro r _
    simp only [q, div_pow, ← sum_div]
    have hn := GrowthAlignment.rowSquare (x r)
    rw [Fintype.sum_unique] at hn
    rw [← hn]
    exact div_self_le_one _
  have ht : (Fintype.card σ : ℝ) * Fintype.card ι ≤ ∑ i, t i := by
    rw [Fintype.sum_prod_type, sum_comm,
      ← show (∑ _ : σ, (Fintype.card ι : ℝ)) = (Fintype.card σ : ℝ) * Fintype.card ι by simp]
    apply sum_le_sum
    intro h _
    exact clipped (fun r => x r () h) (fun r => y r h) (fun r => z r h) (he h)
  have htc (i) : t i ≤ c i * q i := by
    refine (min_le_right (1:ℝ) _).trans ?_
    unfold c q
    by_cases hz : x i.1 = 0
    · simp [hz]
    rw [← mul_div_assoc]
    apply le_of_eq
    apply (eq_div_iff (norm_ne_zero_iff.mpr hz)).mpr
    ring
  have h := aggregate q c t (fun i => by unfold q; positivity)
    (fun i => by unfold c; positivity) (fun i => by unfold t; positivity)
    (fun _ => min_le_left _ _) htc
  have hc : ∑ i, c i = cost x y z := by rw [Fintype.sum_prod_type]; rfl
  rw [hc] at h
  exact (pow_le_pow_left₀ (by positivity) ht 3).trans
    (h.trans (mul_le_mul_of_nonneg_left hq (sq_nonneg _)))

/-- A retained row of the second or third map. -/
def retain (h : σ) (Y : Matrix Unit (σ × ι) 𝕜) : Matrix Unit ι 𝕜 :=
  Matrix.of fun _ i => Y () (h,i)

omit [DecidableEq ι] in
theorem retain_le (h : σ) (Y : Matrix Unit (σ × ι) 𝕜) :
    ‖retain h Y‖ ≤ ‖Y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [GrowthAlignment.rowSquare, Fintype.sum_unique, Fintype.sum_prod_type, retain,
    Matrix.of_apply]
  exact single_le_sum (f := fun k => ∑ i, ‖Y () (k,i)‖^2)
    (fun k _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ h)

/-- The single scalar per original block is arbitrary. Require the
appropriate dot product in each matched output block. Other output
coefficients are unrestricted, so full separation is stronger. -/
def Separates (x : τ → Matrix Unit σ 𝕜) (Y Z : τ → σ → Matrix Unit (σ × ι) 𝕜) : Prop :=
  ∀ (a : σ → 𝕜) (h : σ) (i j : ι),
    (∑ r, ∑ k, a k * (x r () h * (Y r k () (h,i) * Z r k () (h,j)))) =
      if i = j then a h else 0

/-- Literal growth of substituting the standard decomposition of the
shared-label dot product. Every interpolated copy counts separately. -/
theorem literal (x : τ → Matrix Unit σ 𝕜) (Y Z : τ → σ → Matrix Unit (σ × ι) 𝕜)
    (hs : Separates x Y Z) :
    ((Fintype.card σ : ℝ) * Fintype.card ι)^3 ≤
      cost x Y Z ^ 2 * Fintype.card τ := by
  classical
  let y := fun r h => Matrix.of (fun _ : Unit => fun i : ι => star (Y r h () (h,i)))
  let z := fun r h => retain h (Z r h)
  have he (h) : ∑ r, x r () h • ((y r h)ᴴ * z r h) = 1 := by
    ext i j
    have hu := hs (fun k => if k = h then 1 else 0) h i j
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, y, z, retain,
      Matrix.one_apply, ite_mul] using hu
  have hc : cost x y z ≤ cost x Y Z := by
    refine sum_le_sum fun r _ => sum_le_sum fun h _ => ?_
    have hy : ‖y r h‖ = ‖retain h (Y r h)‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp [GrowthAlignment.rowSquare,y,retain]
    rw [hy]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (retain_le h (Y r h)) (retain_le h (Z r h))
        (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have hn : 0 ≤ cost x y z := by unfold cost; positivity
  exact (bound x y z he).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hc 2)
    (by positivity))

#print axioms clipped
#print axioms aggregate
#print axioms bound
#print axioms literal
end
end GrowthGadget
