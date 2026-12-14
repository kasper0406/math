import GrowthSharedUniversal

/-! Pairwise-independent real signs for composing an arbitrary outer
formula with entangled copies. -/
namespace GrowthBatch
open Matrix Finset GrowthShared
open scoped Matrix.Norms.Frobenius
noncomputable section

abbrev Sign (α : Type) := α → Bool

variable {α I J K 𝕜 : Type} [RCLike 𝕜] [Fintype α] [DecidableEq α]
  [Fintype I] [Fintype J] [Fintype K]

def sgn (𝕜 : Type) [RCLike 𝕜] (e : Sign α) (i : α) : 𝕜 := if e i then -1 else 1

omit [Fintype α] [DecidableEq α] in
@[simp] theorem sgn_sq (e : Sign α) (i : α) : sgn 𝕜 e i * sgn 𝕜 e i = 1 := by
  simp [sgn]; split <;> simp

omit [Fintype α] [DecidableEq α] in
@[simp] theorem sgn_star (e : Sign α) (i : α) : (starRingEnd 𝕜) (sgn 𝕜 e i) = sgn 𝕜 e i := by
  unfold sgn; split <;> simp

def toggle (i : α) (e : Sign α) : Sign α := fun j => if j = i then !(e j) else e j

omit [Fintype α] in
theorem toggle_twice (i : α) : Function.Involutive (toggle i) := by
  intro e; funext j
  by_cases hj : j = i <;> simp [toggle,hj]

def flipAt (i : α) : Equiv.Perm (Sign α) :=
  ⟨toggle i,toggle i,toggle_twice i,toggle_twice i⟩

def xorWith (e : Sign α) : Equiv.Perm (Sign α) :=
  let f := fun t : Sign α => fun i => xor (e i) (t i)
  have he : Function.Involutive f := by
    intro t; funext i
    dsimp [f]
    cases e i <;> cases t i <;> rfl
  ⟨f,f,he,he⟩

omit [Fintype α] [DecidableEq α] in
theorem triple (e f : Sign α) (i : α) :
    sgn 𝕜 e i * (sgn 𝕜 f i * sgn 𝕜 (xorWith e f) i) = 1 := by
  change sgn 𝕜 e i * (sgn 𝕜 f i * (if xor (e i) (f i) then -1 else 1)) = 1
  unfold sgn
  cases e i <;> cases f i <;> simp

theorem orth (i j : α) :
    ∑ e : Sign α, sgn 𝕜 e i * sgn 𝕜 e j =
      if i = j then (Fintype.card (Sign α) : 𝕜) else 0 := by
  by_cases h : i = j
  · subst j; simp
  simp only [h,↓reduceIte]
  have hs := Equiv.sum_comp (flipAt i) (fun e => sgn 𝕜 e i * sgn 𝕜 e j)
  have he (e) : sgn 𝕜 (flipAt i e) i * sgn 𝕜 (flipAt i e) j =
      -(sgn 𝕜 e i * sgn 𝕜 e j) := by
    change sgn 𝕜 (toggle i e) i * sgn 𝕜 (toggle i e) j = _
    simp only [sgn,toggle,Ne.symm h,↓reduceIte]
    cases e i <;> cases e j <;> simp
  simp only [he,sum_neg_distrib] at hs
  linear_combination -hs / 2

theorem scalar_square (f : α → 𝕜) :
    (∑ e : Sign α, ‖∑ i, sgn 𝕜 e i * f i‖^2) =
      (Fintype.card (Sign α) : ℝ) * ∑ i, ‖f i‖^2 := by
  have he (e : Sign α) :
      ((‖∑ i, sgn 𝕜 e i * f i‖^2 : ℝ) : 𝕜) =
      ∑ i, ∑ j, (sgn 𝕜 e i * sgn 𝕜 e j) * (f i * (starRingEnd 𝕜) (f j)) := by
    rw [RCLike.ofReal_pow,← RCLike.mul_conj,map_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [map_mul,sgn_star]; ring
  apply RCLike.ofReal_injective (K:=𝕜)
  rw [RCLike.ofReal_sum,RCLike.ofReal_mul,RCLike.ofReal_sum]
  simp only [he]
  rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← sum_mul,orth,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [RCLike.mul_conj,RCLike.ofReal_pow,RCLike.ofReal_natCast]

def signed (e : Sign α) (f : α → Row 𝕜 I) : Row 𝕜 I :=
  Matrix.of fun _ j => ∑ i, sgn 𝕜 e i * f i () j

theorem row_square (f : α → Row 𝕜 I) :
    (∑ e : Sign α, ‖signed e f‖^2) =
      (Fintype.card (Sign α) : ℝ) * ∑ i, ‖f i‖^2 := by
  simp only [GrowthAlignment.rowSquare,Fintype.sum_unique,signed,Matrix.of_apply]
  rw [sum_comm,sum_comm (f := fun i j => ‖f i default j‖^2),mul_sum]
  exact sum_congr rfl fun j _ => scalar_square (fun i => f i () j)

def rms (f : α → Row 𝕜 I) : ℝ := Real.sqrt (∑ i, ‖f i‖^2)

theorem signs (X : α → Row 𝕜 I) (Y : α → Row 𝕜 J) (Z : α → Row 𝕜 K) :
    (∑ p : Sign α × Sign α, ‖signed p.1 X‖ *
      (‖signed p.2 Y‖ * ‖signed (xorWith p.1 p.2) Z‖)) ≤
      (Fintype.card (Sign α) : ℝ)^2 * (rms X * (rms Y * rms Z)) := by
  let f (p : Sign α × Sign α) := ‖signed p.1 X‖ * ‖signed p.2 Y‖
  let g (p : Sign α × Sign α) := ‖signed (xorWith p.1 p.2) Z‖
  have he : ∑ p, (f p)^2 =
      ((Fintype.card (Sign α) : ℝ) * (∑ i, ‖X i‖^2)) *
      ((Fintype.card (Sign α) : ℝ) * (∑ i, ‖Y i‖^2)) := by
    simp only [f,Fintype.sum_prod_type,mul_pow,← mul_sum,← sum_mul,row_square]
  have hg : ∑ p, (g p)^2 = (Fintype.card (Sign α) : ℝ) *
      ((Fintype.card (Sign α) : ℝ) * (∑ i, ‖Z i‖^2)) := by
    have hh (e : Sign α) := Equiv.sum_comp (xorWith e) (fun u => ‖signed u Z‖^2)
    simp only [g,Fintype.sum_prod_type,hh,row_square,sum_const,card_univ,nsmul_eq_mul]
  simp only [← mul_assoc]
  apply le_of_sq_le_sq _ (by unfold rms; positivity)
  apply (sum_mul_sq_le_sq_mul_sq univ f g).trans
  rw [he,hg]
  simp only [rms,mul_pow,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  exact le_of_eq (by ring)
#print axioms signs
end
end GrowthBatch
