import SmithLiftPolar

/-! Elementary polarization of a degree n homogeneous polynomial on
a coordinate space, including its value on the diagonal. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {K Z : Type} [Field K] {n : ℕ} {P : (Z → K) → K}

/-- A finite sum of degree n coordinate monomials. -/
def Degree (n : ℕ) (P : (Z → K) → K) :=
  ∃ (S : Type) (_ : Fintype S) (q : S → K) (x : S → Fin n → Z),
    ∀ v, P v = ∑ s, q s * ∏ i, v (x s i)

def blend (y : Fin n → Z → K) (b : Fin n → Bool) : Z → K :=
  fun z => ∑ i, y i z * (if b i then 1 else 0)

def polar (P : (Z → K) → K) (y : Fin n → Z → K) :=
  ∑ b, signMask K b * P (blend y b)

theorem polar_expand {S : Type} [Fintype S] (q : S → K) (x : S → Fin n → Z)
    (hp : ∀ v, P v = ∑ s, q s * ∏ i, v (x s i)) (y : Fin n → Z → K) :
    polar P y = ∑ s, q s * ∑ σ : Slots n, ∏ i, y i (x s (σ.symm i)) := by
  simp only [polar,hp,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_sum]
  have he := mask_product (fun i j => y j (x s i))
  refine Eq.trans ?_ (Eq.trans (congrArg (q s * ·) he) ?_)
  · rw [mul_sum]
    exact sum_congr rfl fun b _ => mul_left_comm _ _ _
  refine congrArg (q s * ·) (sum_congr rfl fun σ _ => ?_)
  simpa only [Equiv.symm_apply_apply] using Equiv.prod_comp σ (fun i => y i (x s (σ.symm i)))

theorem Degree.diagonal (hp : Degree n P) (y : Z → K) :
    polar P (fun _ : Fin n => y) = (n.factorial : K) * P y := by
  obtain ⟨S,hs,q,x,h⟩ := hp
  rw [polar_expand q x h,h,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have he (σ : Slots n) : ∏ i, y (x s (σ.symm i)) = ∏ i, y (x s i) :=
    Equiv.prod_comp σ.symm (fun i => y (x s i))
  simp only [he,sum_const,card_univ,Slots,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem Degree.expand {D : Type} [Fintype D] (hp : Degree n P)
    (w : Fin n → D → K) (y : Fin n → D → Z → K) :
    polar P (fun i z => ∑ j, w i j * y i j z) =
      ∑ a : Fin n → D, (∏ i, w i (a i)) * polar P (fun i => y i (a i)) := by
  obtain ⟨S,hs,q,x,h⟩ := hp
  simp only [polar_expand q x h,Fintype.prod_sum,prod_mul_distrib,mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin n → D)))]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm (s := (univ : Finset (Fin n → D)))]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun a _ => ?_
  exact mul_left_comm _ _ _

theorem Degree.scale (hp : Degree n P) (w : Fin n → K) (y : Fin n → Z → K) :
    polar P (fun i z => w i * y i z) = (∏ i, w i) * polar P y := by
  simpa only [Fintype.sum_unique] using hp.expand (fun i (_ : Unit) => w i) (fun i _ => y i)

#print axioms Degree.expand
#print axioms Degree.diagonal
end
end SmithMixed.Flag.Joint.Highest
