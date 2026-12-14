import SmithCertified
import SmithUniformBond

/-! Product additivity from residue tests. This theorem concerns all
invertible changes on each grouped bond of a fixed presentation. -/
namespace SmithGauge
open Matrix Finset SmithMixed
open scoped NNReal Kronecker
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0) {m n : ℕ}

def joinList (d : Fin m → K) (f : Fin n → K) (i : Fin (m*n)) :=
  d (finProdFinEquiv.symm i).1 * f (finProdFinEquiv.symm i).2

theorem join_diag (d : Fin m → K) (f : Fin n → K) :
    join (diagonal d) (diagonal f) = diagonal (joinList d f) := by
  ext i j
  obtain ⟨⟨a,b⟩,rfl⟩ := (@finProdFinEquiv m n).surjective i
  obtain ⟨⟨c,e⟩,rfl⟩ := (@finProdFinEquiv m n).surjective j
  by_cases h : a=c <;> by_cases k : b=e <;>
    simp [join,joinList,h,k]

theorem join_gibbs {d : Fin m → K} {f : Fin n → K}
    {p : Price.Law (Fin m)} {q : Price.Law (Fin n)} {a : ℝ}
    (hp : Gibbs v a d p) (hq : Gibbs v a f q) :
    Gibbs v a (joinList d f) (joinLaw p q) := by
  have he : ∑ i, (v (joinList d f i) : ℝ)^a =
      (∑ i, (v (d i) : ℝ)^a) * (∑ j, (v (f j) : ℝ)^a) := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, sum_mul_sum]
    simp only [joinList,Equiv.symm_apply_apply,map_mul,NNReal.coe_mul,
      Real.mul_rpow (by positivity : 0 ≤ (v _ : ℝ)) (by positivity : 0 ≤ (v _ : ℝ))]
  intro i
  obtain ⟨⟨b,c⟩,rfl⟩ := (@finProdFinEquiv m n).surjective i
  rw [joinLaw_apply,hp,hq,div_mul_div_comm,he,joinList,Equiv.symm_apply_apply,
    map_mul,NNReal.coe_mul,Real.mul_rpow (by positivity) (by positivity)]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {owner : Half E → V} {r s : E → ℕ} {a : E → ℝ}
    {P Q : V → Type} [∀ x, Fintype (P x)] [∀ x, Fintype (Q x)]
    {T : Tables v.valuationSubring owner r P} {U : Tables v.valuationSubring owner s Q}
    {d : ∀ e, Fin (r e) → K} {f : ∀ e, Fin (s e) → K}
    {p : ∀ e, Price.Law (Fin (r e))} {q : ∀ e, Price.Law (Fin (s e))}

def ProductTest (T : Tables v.valuationSubring owner r P)
    (U : Tables v.valuationSubring owner s Q)
    (p : ∀ e, Price.Law (Fin (r e))) (q : ∀ e, Price.Law (Fin (s e))) : Prop :=
  ∀ x, Balanced v (joinTable (Width owner r x) (Width owner s x)
    (residueTable v (T x)) (residueTable v (U x)))
    (fun h : Ends owner x => joinLaw (p h.val.1) (q h.val.1))

def integralJoin (T : Tables v.valuationSubring owner r P)
    (U : Tables v.valuationSubring owner s Q) :
    Tables v.valuationSubring owner (r*s) (fun x => P x × Q x) := fun x i =>
  let l := splitLabels (Width owner r x) (Width owner s x) i.2
  T x (i.1.1,l.1) * U x (i.1.2,l.2)

omit [Fintype V] [∀ x, Fintype (P x)] [∀ x, Fintype (Q x)] in
theorem certified_product (ht : Certified v owner r a T d p)
    (hu : Certified v owner s a U f q) (hb : ProductTest v T U p q) :
    Certified v owner (r*s) a (integralJoin v T U)
      (fun e => joinList (d e) (f e)) (fun e => joinLaw (p e) (q e)) := by
  refine ⟨ht.positive,fun e i => mul_ne_zero (ht.perfect e _) (hu.perfect e _),?_,
    fun e => join_gibbs v (ht.law e) (hu.law e),?_⟩
  · intro x
    obtain ⟨⟨j,y⟩,hy⟩ := ht.unit x
    obtain ⟨⟨k,z⟩,hz⟩ := hu.unit x
    let l := splitLabels (Width owner r x) (Width owner s x)
    refine ⟨((j,k),l.symm (y,z)),?_⟩
    change v ((T x (j,(l (l.symm (y,z))).1) : K)*(U x (k,(l (l.symm (y,z))).2) : K)) = 1
    rw [Equiv.apply_symm_apply,map_mul,hy,hz,one_mul]
  · intro x
    have he : residueTable v (integralJoin v T U x) =
        joinTable (Width owner r x) (Width owner s x)
          (residueTable v (T x)) (residueTable v (U x)) := by
      funext i
      exact map_mul (IsLocalRing.residue v.valuationSubring) _ _
    rw [he]
    exact hb x

theorem certified_add (ht : Certified v owner r a T d p)
    (hu : Certified v owner s a U f q) (hb : ProductTest v T U p q) :
    orbitInf v owner (r*s) a
      (joinTables owner r s (ambient v owner r T) (ambient v owner s U))
      (joinBonds r s (diagBonds r d) (diagBonds s f)) =
    orbitInf v owner r a (ambient v owner r T) (diagBonds r d) +
      orbitInf v owner s a (ambient v owner s U) (diagBonds s f) := by
  have hm : joinBonds r s (diagBonds r d) (diagBonds s f) =
      diagBonds (r*s) (fun e => joinList (d e) (f e)) :=
    funext fun e => join_diag _ _
  have heq : joinTables owner r s (ambient v owner r T) (ambient v owner s U) =
      ambient v owner (r*s) (integralJoin v T U) := rfl
  rw [hm,heq,certified_inf v _ _ _ _ _ _ (certified_product v ht hu hb),
    certified_inf v _ _ _ _ _ _ ht,certified_inf v _ _ _ _ _ _ hu,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have hn (n : ℕ) (g : Fin n → K) (h : ∀ i, g i ≠ 0) : (diagonal g).det ≠ 0 := by
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr (fun i _ => h i)
  have he (n : ℕ) (g : Fin n → K) (h : ∀ i, g i ≠ 0)
      (p : Price.Law (Fin n)) : diagonal g ≠ 0 := by
    have : Nonempty (Fin n) := by
      by_contra! h
      have hh := p.total
      simp at hh
    exact fun h0 => hn n g h (by rw [h0,det_zero])
  rw [← join_diag,log_join v _ (ht.positive e) _ _
    (he _ _ (ht.perfect e) (p e)) (he _ _ (hu.perfect e) (q e))]

omit [Fintype V] in
theorem uniform_test (ht : Certified v owner r a T d p)
    (hu : Certified v owner s a U f q)
    (hp : ∀ e i j, (p e).w i = (p e).w j) (hq : ∀ e i j, (q e).w i = (q e).w j)
    (hprod : ∀ x, Flag.UniformProduct (Residue v) (Ends owner x)) :
    ProductTest v T U p q :=
  fun x => balanced_join_uniform v (hprod x) (fun i => hp i.val.1)
    (fun i => hq i.val.1) (ht.balance x) (hu.balance x)

end
end SmithGauge
