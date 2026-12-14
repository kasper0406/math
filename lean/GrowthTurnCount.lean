import GrowthTurnTail

/-! The sum of the matrix ranks on a single leg is at least n³.
At equality all nonzero spectral components contribute exactly one to
the trace after transposing one wire. -/
namespace GrowthTurn
open Matrix GrowthExact GrowthDual Finset
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype τ]

theorem rank_eq (A : Matrix ι ι 𝕜) :
    A.rank = (univ.filter fun i => sigma A i ≠ 0).card := by
  classical
  have hh : (gramA A).rank = A.rank := by
    rw [gramA,rank_conjTranspose_mul_self,unitFactor]
    by_cases h : A = 0
    · simp [h]
    · exact Matrix.rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero (RCLike.ofReal_ne_zero.mpr
          (norm_ne_zero_iff.mpr h))))
  rw [← hh,(psd A).isHermitian.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
  congr 1
  apply filter_congr
  intro i _
  rw [← sigma_sq]
  simp

variable (A B C : τ → Matrix ι ι 𝕜)

def active : Finset (τ × ι) := univ.filter fun t => sigma (A t.1) t.2 ≠ 0

theorem active_card : Fintype.card (active A) = ∑ t, (A t).rank := by
  classical
  rw [Fintype.card_coe]
  simp only [active,rank_eq,Finset.card_filter,Fintype.sum_prod_type]

def U : Matrix (ι × ι × ι) (active A) 𝕜 :=
  Matrix.of fun z p => left (A p.val.1) (B p.val.1) (a (A p.val.1) p.val.2) z ()

def V : Matrix (active A) (ι × ι × ι) 𝕜 :=
  Matrix.of fun p z => (right (C p.val.1) (c (A p.val.1) p.val.2))ᴴ () z

variable (hid : ∑ t, term (A t) (B t) (C t) = 1)
include hid

theorem active_exact : U A B * V A C = 1 := by
  have he := resolution A B C (fun t => a (A t)) (fun t => c (A t)) hid
    (fun t => expansion (A t))
  rw [← he]
  ext i j
  rw [Matrix.mul_apply,Matrix.sum_apply]
  apply Fintype.sum_of_injective (fun t : active A => t.val) Subtype.val_injective
  · intro t ht
    have hh : sigma (A t.1) t.2 = 0 := by
      by_contra hn
      exact ht ⟨⟨t,mem_filter.mpr ⟨mem_univ _,hn⟩⟩,rfl⟩
    have hz : left (A t.1) (B t.1) (a (A t.1) t.2) = 0 := by
      apply norm_eq_zero.mp
      rw [left_norm,a_norm,hh,zero_mul,mul_zero]
    rw [hz,Matrix.zero_mul,Matrix.zero_apply]
  · intro t
    rw [Matrix.mul_apply,Fintype.sum_unique]
    rfl

theorem count : Fintype.card ι ^ 3 ≤ ∑ t, (A t).rank := by
  have h := rank_mul_le_left (U A B) (V A C)
  rw [active_exact A B C hid,rank_one,Fintype.card_prod,Fintype.card_prod] at h
  rw [← active_card]
  exact (le_of_eq (by ring)).trans (h.trans (rank_le_card_width _))

theorem gain_one (he : ∑ t, (A t).rank = Fintype.card ι ^ 3) (t : τ) (i : ι)
    (hi : sigma (A t) i ≠ 0) : gain (A t) (B t) (C t) i = 1 := by
  classical
  have hs : Fintype.card (ι × ι × ι) = Fintype.card (active A) := by
    rw [active_card,he,Fintype.card_prod,Fintype.card_prod]
    ring
  have hv := (Matrix.mul_eq_one_comm_of_card_eq _ _ 𝕜 hs).mp (active_exact A B C hid)
  let p : active A := ⟨(t,i),mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hh := congrArg (fun Z => Z p p) hv
  rw [Matrix.one_apply_eq,Matrix.mul_apply] at hh
  rw [gain,← signed_mass,trace_mul_comm]
  refine Eq.trans ?_ (show RCLike.re (1:𝕜) = 1 from RCLike.one_re)
  congr 1
  rw [Matrix.trace,Fintype.sum_unique,diag_apply,Matrix.mul_apply]
  exact hh

#print axioms count
#print axioms gain_one
end
end GrowthTurn
