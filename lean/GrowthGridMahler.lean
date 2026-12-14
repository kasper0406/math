import GrowthGridSquare

/-! A finite algebraic proof of the linear-factor Mahler bound. -/
namespace GrowthGrid
open Polynomial Finset
noncomputable section
variable {K : Type*} [RCLike K] {p q : K[X]} {n d m w : ℕ} {a b ρ : ℝ}
open scoped ComplexConjugate
variable {S A H : Finset K} {i k : K}

def product (a b : K → K) (S : Finset K) := ∏ j ∈ S, line (a j) (b j)
def size (a b : K → K) (S : Finset K) := ∏ j ∈ S, max (‖a j‖/16) ‖b j‖

theorem degree_product (a b : K → K) (S : Finset K) :
    (product a b S).natDegree ≤ S.card := by
  refine (natDegree_prod_le _ _).trans ?_
  have h (j : K) (_ : j ∈ S) : (line (a j) (b j)).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans_eq natDegree_X
    simp
  simpa using sum_le_sum h

theorem mahler_sq (a b : K → K) (S : Finset K) (p : K[X])
    (hn : S.card+p.natDegree < n) :
    (size a b S * ‖p.coeff 0‖)^2 ≤ sqMass n (product a b S * p) := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty =>
    simp only [product,size,prod_empty,one_mul,sqMass]
    have h0 : 0 ∈ range n := mem_range.mpr (by omega)
    simpa using single_le_sum (f:=fun j => (‖p.coeff j‖ * (1/16:ℝ)^j)^2)
      (fun _ _ => sq_nonneg _) h0
  | @insert j S hj ih =>
    rw [card_insert_of_notMem hj] at hn
    have hh (u v : K) : (size a b S * (‖v‖ * ‖p.coeff 0‖))^2 ≤
        sqMass n (line u v * (product a b S * p)) := by
      have hl : (line u v).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans_eq natDegree_X)
          (by simp))
      have ht := ih (line u v * p) (by have := natDegree_mul_le (p:=line u v) (q:=p); omega)
      rw [line_zero,norm_mul,mul_left_comm (product a b S)] at ht
      exact ht
    rw [show size a b (insert j S) = max (‖a j‖/16) ‖b j‖ * size a b S by
      exact prod_insert hj,show product a b (insert j S) = line (a j) (b j) * product a b S by
      exact prod_insert hj,mul_comm (max _ _),mul_assoc,mul_assoc]
    rcases le_total (‖a j‖/16) ‖b j‖ with h|h
    · rw [max_eq_right h]
      exact hh _ _
    rw [max_eq_left h]
    have ht := hh (16*conj (b j)) (conj (a j)/16)
    rw [norm_div,RCLike.norm_ofNat,RCLike.norm_conj] at ht
    have hd : (product a b S * p).natDegree + 1 < n := by
      have := natDegree_mul_le (p:=product a b S) (q:=p)
      have := degree_product a b S
      omega
    cases n with
    | zero => omega
    | succ n =>
      have he := reflection (a j) (b j) (product a b S * p) n
      rw [coeff_eq_zero_of_natDegree_lt (by omega),norm_zero] at he
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_eq_zero] at he
      exact ht.trans_eq he.symm

theorem mahler (a b : K → K) (hs : S.card < n) :
    size a b S ≤ mass (1/16) n (product a b S) := by
  have ht := mahler_sq a b S 1 (n:=n) (by simpa using hs)
  simp only [coeff_one_zero,norm_one,mul_one] at ht
  exact le_of_sq_le_sq (ht.trans (sum_sq_le_sq_sum_of_nonneg (fun j _ => by positivity)))
    (mass_nn (by norm_num) _ _)

#print axioms mahler
end
end GrowthGrid
