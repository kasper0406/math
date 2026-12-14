import GrowthFusionResidual
import GrowthFilterFrame

/-! A sparse Latin-square list passes all the capped filter tests.
It misses multiplication coefficients at every size above one. -/
namespace GrowthFusion.Filter.Latin
open Matrix GrowthTriple GrowthFilter GrowthExact Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup ι]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "M" => Matrix ι ι ℂ

def left (t : I) := (n:ℂ) • (GrowthFilter.unit t : M)
def y : I ≃ I where
  toFun t := (t.2,t.1+t.2)
  invFun u := (u.2-u.1,u.1)
  left_inv t := by simp
  right_inv t := by simp
def z : I ≃ I where
  toFun t := (t.1+t.2,t.1)
  invFun u := (u.2,u.1-u.2)
  left_inv t := by simp
  right_inv t := by simp

def mid (t : I) : M := GrowthFilter.unit (y t)
def right (t : I) : M := GrowthFilter.unit (z t)
def prob (_ : I) : ℝ := 1/n^2

omit [AddCommGroup ι] in
theorem scaled (L : U) (t : I) :
    ‖L * column (flat left t)‖ = n * ‖L * column (flat GrowthFilter.unit t)‖ := by
  have he : column (flat left t) = (n:ℂ) • column (flat GrowthFilter.unit t) := by
    ext i j : 1
    rfl
  rw [he,Matrix.mul_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ n)]

omit [DecidableEq ι] in
theorem mass : ∑ t : I, prob t = 1 := by
  have hn : 0 < n := by exact_mod_cast Fintype.card_pos
  simp only [prob,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  field_simp

theorem price (t : I) : growth (left t) (mid t) (right t) = n := by
  simp only [growth,left,mid,right,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ n),GrowthFilter.unit_norm,mul_one]

theorem test : Witness (left (ι:=ι)) mid right prob (log (n^3)) := by
  have hn : 0 < n := by exact_mod_cast Fintype.card_pos
  refine ⟨mass,fun _ => by unfold prob; positivity,?_⟩
  intro L P Q hl hp hq
  obtain ⟨a,ha,hl'⟩ := basis L hl
  obtain ⟨b,hb,hp'⟩ := basis P hp
  obtain ⟨c,hc,hq'⟩ := basis Q hq
  let v (t : I) := log n + a t + b (y t) + c (z t)
  have he (t : I) : exp (v t) ≤ cost left mid right L P Q t := by
    simp only [v,cost,exp_add,exp_log hn,scaled]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hl' t) hn.le)
      (hp' _) (by positivity) (by positivity)) (hq' _) (by positivity) (by positivity)
  refine ⟨fun i _ => (exp_pos _).trans_le (he i),?_⟩
  have hm := sum_le_sum (s:=univ) (fun t _ => mul_le_mul_of_nonneg_left
    (log_le_log (exp_pos _) (he t)) (show 0 ≤ prob t by unfold prob; positivity))
  apply le_trans _ (add_le_add le_rfl hm)
  simp only [GrowthFraction.entropy,Real.log_exp,v,mul_add,sum_add_distrib,← sum_mul,mass,one_mul]
  have hw (f : I → ℝ) : ∑ t, prob t * f t = (1/n^2)*∑ t, f t := by simp [prob,mul_sum]
  have h1 : ∑ t : I, b (y t) = 0 := (Equiv.sum_comp y b).trans hb
  have h2 : ∑ t : I, c (z t) = 0 := (Equiv.sum_comp z c).trans hc
  rw [hw a,hw (fun t => b (y t)),hw (fun t => c (z t)),ha,h1,h2]
  have h3 : ∑ t : I, prob t * log (prob t) = log (1/n^2) := by
    have hg := congrArg (fun u : ℝ => u*log (1/n^2)) (mass (ι:=ι))
    simpa only [sum_mul,one_mul,prob] using hg
  rw [h3,log_div one_ne_zero (by positivity),log_one,log_pow,log_pow]
  push_cast
  linarith



theorem matched (t : I) : ∑ p, GrowthTriple.atom left mid right 1 1 1 t p = (1:ℂ) := by
  let q := (t,y t,z t)
  rw [sum_eq_single q]
  · have hh : target (1:U) 1 1 q = 1 := by
      change target (1:U) 1 1 (t,(t.2,t.1+t.2),(t.1+t.2,t.1)) = 1
      rw [GrowthTriple.single 1 t t]
      simp
    simp [GrowthTriple.atom,hh,flat,left,mid,right,GrowthFilter.unit,q]
  · rintro ⟨i,j,k⟩ _ h
    by_cases h1 : i=t
    · by_cases h2 : j=y t
      · have h3 : k ≠ z t := fun h3 => h (by simp [q,h1,h2,h3])
        simp [GrowthTriple.atom,flat,mid,right,GrowthFilter.unit,h3]
      simp [GrowthTriple.atom,flat,mid,GrowthFilter.unit,h2]
    simp [GrowthTriple.atom,flat,left,GrowthFilter.unit,h1]
  · simp

theorem group {σ : Type} [DecidableEq σ] (P : I → σ) (B0 : σ → ℝ)
    (hr : Response left mid right P B0) (s : σ) :
    n^3 * ∑ t ∈ univ.filter (fun t => P t = s), prob t ≤ B0 s := by
  have hn : 0 < n := by exact_mod_cast Fintype.card_pos
  have h1 : Orth (1:U) := by simp [Orth]
  have h := hr.2 1 1 1 h1 h1 h1 s (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => norm_one) (fun _ => norm_one) (fun _ => norm_one)
  simp only [mul_one] at h
  rw [sum_comm] at h
  simp only [matched,sum_const,nsmul_eq_mul,mul_one,Complex.norm_natCast] at h
  apply le_trans _ ((le_div_iff₀ hn).mp h)
  simp only [prob,sum_const,nsmul_eq_mul]
  apply le_of_eq
  field_simp

theorem failure [Nontrivial ι] :
    ∑ t : I, term (left t) (mid t) (right t) ≠ 1 := by
  intro he
  obtain ⟨k,hk⟩ := exists_ne (0:ι)
  have hc := GrowthTriple.coefficient left mid right he ((0,0),(0,k),(k,0))
  have hz (t : I) : flat left t (0,0) * (flat mid t (0,k) * flat right t (k,0)) = 0 := by
    by_cases ht : (0,0) = t
    · subst t
      simp [flat,mid,GrowthFilter.unit,y,hk]
    simp [flat,left,GrowthFilter.unit,ht]
  simp only [hz,sum_const_zero,raw,and_self,ite_true] at hc
  exact zero_ne_one hc



theorem barrier [Nontrivial ι] :
    (∑ t : I, growth (left t) (mid t) (right t)) = n^3 ∧
    Witness left mid right (prob (ι:=ι)) (log (n^3)) ∧
    (∀ t : I, n^3 * prob t = growth (left t) (mid t) (right t)) ∧
    (∀ (σ : Type) [DecidableEq σ] (P : I → σ) (B0 : σ → ℝ),
      Response left mid right P B0 → ∀ s,
      n^3 * ∑ t ∈ univ.filter (fun t => P t = s), prob t ≤ B0 s) ∧
    (∑ t : I, term (left t) (mid t) (right t)) ≠ 1 := by
  refine ⟨?_,test,?_,fun _ _ => group,failure⟩
  · simp only [price,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
    ring
  · intro t
    have hn : 0 < n := by exact_mod_cast Fintype.card_pos
    rw [price,prob]
    field_simp

#print axioms test
#print axioms group
#print axioms failure
#print axioms barrier
end
end GrowthFusion.Filter.Latin
