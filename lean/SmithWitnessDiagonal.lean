import SmithWitnessBasis
import Mathlib.Algebra.Polynomial.Roots

/-! Pairwise determinant-one diagonal substitutions recover the exact
row content of a multilinear form over an infinite field. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {K D : Type} [Field K] [DecidableEq D] [Fintype D] {n a : ℕ}

theorem powers [Infinite K] {m n : ℕ} (h : ∀ z : K, z ≠ 0 → z^m = z^n) : m = n := by
  have he : (Polynomial.X : Polynomial K)^(m+1) = Polynomial.X^(n+1) := by
    apply Polynomial.funext
    intro z
    simp only [Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_mul,pow_succ]
    by_cases hz : z = 0
    · simp [hz]
    rw [h z hz]
  simpa using congrArg Polynomial.natDegree he

def torus (d : D → ℕ) (H : Word n D → K) :=
  ∀ x i j (z : K), z ≠ 0 →
    z^((places x i).card + d j) * H x = z^((places x j).card + d i) * H x

theorem torus.content [Infinite K] {d : D → ℕ} {H : Word (n+a) D → K}
    (h : torus d H) (hd : ∑ j, d j = n) (x : Word (n+a) D) (hx : H x ≠ 0) :
    Content (fun i => d i + a / Fintype.card D) x := by
  intro i
  have he (j : D) : (places x i).card + d j = (places x j).card + d i :=
    powers fun z hz => mul_right_cancel₀ hx (h x i j z hz)
  have hc : ∑ j, (places x j).card = n+a := by
    simp only [places]
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  have hs := sum_congr (s₁ := univ) rfl (fun j _ => he j)
  simp only [sum_add_distrib,hd,hc,sum_const,card_univ,smul_eq_mul] at hs
  have hp : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨i⟩
  have hl : Fintype.card D * (places x i).card = a + Fintype.card D * d i := by omega
  have hdiv := congrArg (· / Fintype.card D) hl
  rw [Nat.mul_div_cancel_left _ hp, Nat.add_mul_div_left _ _ hp] at hdiv
  exact hdiv.trans (Nat.add_comm _ _)


section Lifting
variable {L E I : Type} [Fintype L] [DecidableEq L] [Fintype E] [Fintype I]
    {A : L → Type} [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {t : Chart E A} {c : I → E → K} {p : ∀ l, Law (A l)}

/-- What is needed from the lifted forms on a single decorated input.
The endpoint array can be arbitrary. -/
def Lift (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)) :=
  ∀ B : ℕ, ∃ n : ℕ, 0 < n ∧ ∃ (a : L → ℕ) (f d : ∀ l, A l → ℕ)
    (F : Word n I → Extended n a A → K) (v : Word n I → Grid a A → K),
    (∀ l, Function.Injective (f l)) ∧ (∀ l, B*(a l+1) ≤ n) ∧
    (∀ l i, (d l i : ℝ) = n * (p l).w i) ∧
    (∀ j l x, torus (d l) (fun u => F j (Function.update x l u))) ∧
    (∀ j l x i k, f l i < f l k → ∀ u,
      shear i k (fun y => F j (Function.update x l y)) u = F j (Function.update x l u)) ∧
    ∑ j, ∑ u, v j u * evaluate t c j u (F j) ≠ 0

theorem Lift.rows [Infinite K] (h : Lift t c p) : SparseRows t c p := by
  apply sparse_iff.mpr
  intro B
  obtain ⟨n,hn,a,f,d,F,v,hf,ha,hd,ht,hs,he⟩ := h B
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero he
  obtain ⟨u,_,hu⟩ := exists_ne_zero_of_sum_ne_zero hj
  let w := fun l i => d l i + a l / Fintype.card (A l)
  have hc (l : L) : ∑ i, d l i = n := by
    apply Nat.cast_injective (R := ℝ)
    simp only [Nat.cast_sum,hd,← mul_sum,(p l).total,mul_one]
  refine ⟨n,hn,a,f,w,j,u,⟨hf,fun l => ⟨0,by simpa using ha l,fun i => ?_⟩⟩,
    hit_of_fixed j u (F j) (fun l x => ⟨(ht j l x).content (hc l),hs j l x⟩)
      (right_ne_zero_of_mul hu)⟩
  rw [← hd]
  simp [w]

end Lifting
#print axioms torus.content
#print axioms Lift.rows
end
end SmithMixed.Flag.Joint.Highest
