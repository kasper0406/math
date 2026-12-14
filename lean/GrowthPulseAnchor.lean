import GrowthPulseCore

/-! A rank replacement for exact equality of product labels. -/
namespace GrowthPulse
open Finset Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {H A : Type} [Fintype A] [Fintype H] [DecidableEq H]
  (X Y : A → Matrix H H ℂ)
local notation "n" => (Fintype.card H:ℝ)
local notation "S" => (Fintype.card A:ℝ)
local notation "J" => H × H × H
local notation "C" => starRingEnd ℂ

def response (i j k l m o h : H) : ℂ :=
  (↑S:ℂ)⁻¹ * ∑ s, X s i j * Y s m o * C (X s l h * Y s h k)

def anchor (h : H) : Matrix J J ℂ :=
  of fun u v => response X Y u.1 u.2.2 u.2.1 v.1 v.2.2 v.2.1 h

def gram : Matrix J J ℂ :=
  of fun u v => response X Y u.1 u.2.2 v.2.1 v.1 u.2.2 u.2.1 v.2.2

omit [DecidableEq H] in
theorem anchor_rank (h : H) : (anchor X Y h).rank ≤ Fintype.card A := by
  let L : Matrix J A ℂ := of fun u s => (↑S:ℂ)⁻¹ * X s u.1 u.2.2 * C (Y s h u.2.1)
  let R : Matrix A J ℂ := of fun s v => Y s v.2.2 v.2.1 * C (X s v.1 h)
  have he : anchor X Y h = L * R := by
    ext u v
    simp only [anchor,of_apply,response,L,R,Matrix.mul_apply,Finset.mul_sum,map_mul]
    exact sum_congr rfl fun s _ => by ring
  rw [he]
  exact (rank_mul_le_left L R).trans (rank_le_card_width L)

omit [DecidableEq H] in
theorem gram_rank : (gram X Y).rank ≤ Fintype.card A := by
  let L : Matrix J A ℂ := of fun u s => X s u.1 u.2.2 * Y s u.2.2 u.2.1
  let R : Matrix A J ℂ := of fun s v => (↑S:ℂ)⁻¹ * C (L v s)
  have he : gram X Y = L * R := by
    ext u v
    simp only [gram,of_apply,response,L,R,Matrix.mul_apply,Finset.mul_sum]
    exact sum_congr rfl fun s _ => by ring
  rw [he]
  exact (rank_mul_le_left L R).trans (rank_le_card_width L)

variable (hx : ∀ s i j, ‖X s i j‖ = 1) (hy : ∀ s j k, ‖Y s j k‖ = 1)

include hx hy
omit [DecidableEq H] [Fintype H] in
theorem response_le (i j k l m o h : H) : ‖response X Y i j k l m o h‖ ≤ 1 := by
  rw [response,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have he := norm_sum_le univ (fun s => X s i j * Y s m o * C (X s l h * Y s h k))
  simp only [norm_mul,Complex.norm_conj,hx,hy,sum_const,card_univ,nsmul_eq_mul,
    mul_one] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  by_cases hs : S = 0
  · simp [hs]
  rw [inv_mul_cancel₀ hs]

omit [DecidableEq H] [Fintype H] in
theorem anchor_le (h : H) (p : J) : ‖anchor X Y h p p‖ ≤ 1 :=
  response_le X Y hx hy _ _ _ _ _ _ _

omit [DecidableEq H] [Fintype H] in
theorem gram_diag [Nonempty A] (p : J) : gram X Y p p = 1 := by
  simp only [gram,of_apply,response,RCLike.mul_conj,hx,hy,norm_mul,mul_one,one_pow,
    RCLike.ofReal_one,sum_const,card_univ,nsmul_eq_mul]
  simp

theorem gram_bound [Nonempty A] : n^6 ≤ S * ‖gram X Y‖^2 := by
  have he : n^3 ≤ RCLike.re (gram X Y).trace := by
    simp only [trace,diag_apply,gram_diag X Y hx hy,sum_const,card_univ,nsmul_eq_mul,
      mul_one,RCLike.natCast_re]
    rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
    exact le_of_eq (by ring)
  have hh := GrowthSpreadNext.trace_rank (gram X Y) (by positivity) he
  exact le_trans (le_of_eq (by ring)) (hh.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (gram_rank X Y)) (sq_nonneg _)))

omit hx hy in
theorem gram_le : ‖gram X Y‖^2 ≤ ∑ h, ‖anchor X Y h‖^2 := by
  classical
  let f (p : J × J) : H × J × J :=
    (p.2.2.2, (p.1.1,p.2.2.1,p.1.2.2), (p.2.1,p.1.2.1,p.1.2.2))
  have hi : Function.Injective f := by
    rintro ⟨⟨i,k,j⟩,⟨l,o,h⟩⟩ ⟨⟨i',k',j'⟩,⟨l',o',h'⟩⟩ hp
    simp only [f,Prod.mk.injEq] at hp
    rcases hp with ⟨rfl,⟨rfl,rfl,rfl⟩,rfl,rfl,_⟩
    rfl
  let g (q : H × J × J) := ‖anchor X Y q.1 q.2.1 q.2.2‖^2
  have he : ∑ p : J × J, g (f p) ≤ ∑ q, g q := by
    rw [← sum_image hi.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  simpa only [norm_sq,Fintype.sum_prod_type,g,f,anchor,gram,of_apply] using he

#print axioms gram_bound
#print axioms gram_le
#print axioms anchor_rank
end
end GrowthPulse
