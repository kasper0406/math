import GrowthSignalRobust

/-! The table test tolerates arbitrary coefficient changes or deletions.
The cost of the remainder is paid in the original coefficient norm. -/
namespace GrowthSignal
open Matrix GrowthAlignment GrowthFrame GrowthExact GrowthSpreadNext Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 I U V : Type} [RCLike 𝕜] [Fintype I] [DecidableEq I] [Fintype U] [Fintype V]
local notation "n" => (Fintype.card I:ℝ)

omit [DecidableEq I] in
theorem one (x y : I → 𝕜) (hx : ∑ i, ‖x i‖^2 ≤ 1) (hy : ∑ i, ‖y i‖^2 ≤ 1)
    (P : Matrix I I 𝕜) (hp : Pᴴ=P) (hi : P*P=P) :
    ‖((of fun i j => x i * y j) * P).trace‖ ≤ 1 := by
  let X : Matrix I Unit 𝕜 := of fun i _ => x i
  let Y : Matrix Unit I 𝕜 := of fun _ j => y j
  have ha : ‖X‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    simpa [rowSquare,X] using hx
  have hb : ‖Y‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    simpa [rowSquare,Y] using hy
  have hc : ‖P*X‖ ≤ ‖X‖ := le_of_sq_le_sq (proj_contract P hp hi X) (norm_nonneg _)
  have he : of (fun i j => x i * y j) = X * Y := by ext; simp [X,Y,Matrix.mul_apply]
  rw [he,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]
  have hw := (frobenius_norm_mul Y (P*X)).trans (mul_le_mul hb (hc.trans ha) (norm_nonneg _) zero_le_one)
  have hz : ‖Y*(P*X)‖^2 = ‖(Y*(P*X)).trace‖^2 := by rw [rowSquare]; simp [trace]
  apply le_of_sq_le_sq _ zero_le_one
  rw [← hz]
  exact pow_le_pow_left₀ (norm_nonneg _) (hw.trans_eq (one_mul _)) _

theorem deletion (X : U → I → 𝕜) (Y : V → I → 𝕜) (d a : U → V → 𝕜)
    (hx : ∀ u, ∑ i, ‖X u i‖^2 ≤ 1) (hy : ∀ v, ∑ i, ‖Y v i‖^2 ≤ 1)
    {c : ℝ} (he : ∀ i j, ∑ u, ∑ v, d u v * (X u i * Y v j) =
       if i=j then (c:𝕜) else 0) :
    Reaches (action X Y a) c (∑ u, ∑ v, ‖d u v - a u v‖) := by
  intro P hp hi
  let B (u : U) (v : V) : Matrix I I 𝕜 := of fun i j => X u i * Y v j
  have ht : (c:𝕜) • (1 : Matrix I I 𝕜) - action X Y a =
      ∑ u, ∑ v, (d u v - a u v) • B u v := by
    ext i j
    simp only [Matrix.sub_apply,action,Matrix.smul_apply,smul_eq_mul,one_apply,mul_ite,
      mul_one,mul_zero,of_apply,← he,Matrix.sum_apply,B,sub_mul,sum_sub_distrib]
  rw [← sub_le_iff_le_add']
  have hh : c * RCLike.re P.trace - RCLike.re (action X Y a * P).trace =
      RCLike.re (((c:𝕜) • (1 : Matrix I I 𝕜) - action X Y a) * P).trace := by
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,trace_sub,trace_smul,smul_eq_mul,
      map_sub,RCLike.re_ofReal_mul]
  rw [hh,ht]
  simp only [Matrix.sum_mul,trace_sum,map_sum,Matrix.smul_mul,trace_smul,smul_eq_mul]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  refine (RCLike.re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (one _ _ (hx u) (hy v) _ hp hi)

/-- Even if many entries are deleted, or replaced by a simpler table,
a small total price of the changes cannot remove the score obstruction. -/
theorem altered (X : U → Matrix I I 𝕜) (Y Z : V → Matrix I I 𝕜)
    (d a : U → V → 𝕜) (w : U → V → ℝ)
    (hd : resolves X Y Z d 1)
    (hw : ∀ u v, ‖a u v‖ * growth (X u) (Y v) (Z v) ≤ w u v)
    {t : ℝ} (ht : 0 < t) :
    n^3 ≤ n*total w/t + Real.sqrt (total w)*Real.sqrt t*Real.sqrt (score w)
      + ∑ u, ∑ v, ‖d u v - a u v‖ * growth (X u) (Y v) (Z v) := by
  let A (u : U) (p : I × I) := unitFactor (X u) p.1 p.2
  let B (v : V) (p : I × I) := (unitFactor (Y v) * unitFactor (Z v)) p.2 p.1
  let D (b : U → V → 𝕜) u v := b u v * (growth (X u) (Y v) (Z v):𝕜)
  have hg (u v) : 0 ≤ growth (X u) (Y v) (Z v) := by unfold growth; positivity
  have ha (u v) : ‖D a u v‖ ≤ w u v := by
    simpa only [D,norm_mul,RCLike.norm_ofReal,abs_of_nonneg (hg u v)] using hw u v
  have hx (u) : ∑ p, ‖A u p‖^2 ≤ 1 := by
    simp only [A,Fintype.sum_prod_type,← rowSquare]
    exact pow_le_one₀ (norm_nonneg _) (unit_le _)
  have hy (v) : ∑ p, ‖B v p‖^2 ≤ 1 := by
    simp only [B,Fintype.sum_prod_type]
    rw [sum_comm,← rowSquare]
    exact pow_le_one₀ (norm_nonneg _) ((frobenius_norm_mul _ _).trans
      ((mul_le_mul (unit_le _) (unit_le _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))
  have he := normalized_test X Y Z d (contract X Y Z d hd)
  rw [one_mul] at he
  have hh := deletion A B (D d) (D a) hx hy (c:=n) (fun i j => he i.1 i.2 j.1 j.2)
  have hb := robust A B (D a) w ha hx hy (by positivity) ht hh
  simp only [D,← sub_mul,norm_mul,RCLike.norm_ofReal,abs_of_nonneg (hg _ _),
    Fintype.card_prod,Nat.cast_mul] at hb
  exact le_trans (le_of_eq (by ring)) hb

#print axioms deletion
#print axioms altered
end
end GrowthSignal
