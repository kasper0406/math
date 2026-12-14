import GrowthFusionAttenuate

/-! A capped law for the full noncommuting filter family. -/
namespace GrowthFusion.Filter
open GrowthJoint.Fejer Finset Real
open scoped ComplexConjugate
noncomputable section

open Matrix GrowthTriple GrowthFilter GrowthExact
open scoped Matrix.Norms.Frobenius
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
local notation "D" => (ι × ι) × (ι × ι) × (ι × ι)
variable (A B C : τ → Matrix ι ι ℂ)
  (L M N X Y Z : Matrix (ι × ι) (ι × ι) ℂ) (a b c : (ι × ι) → ℝ)
  (hX : Orth X) (hY : Orth Y) (hZ : Orth Z)
  (hid : ∑ t, term (A t) (B t) (C t) = 1)
local notation "g" => (fun t => growth (A t) (B t) (C t))


def augmented : Set (τ → ℝ) :=
  {y | ∃ u x, (∀ t, 0 ≤ u t) ∧ x ∈ family A B C ∧ y = atten A B C u x}

def Law (p : τ → ℝ) : Prop :=
  (∑ t, p t) = 1 ∧ (∀ t, 0 ≤ p t ∧ n^3 * p t ≤ g t) ∧
    ∀ L M N : U, ‖L.det‖ = 1 → ‖M.det‖ = 1 → ‖N.det‖ = 1 →
      (∀ i, 0 < p i → 0 < cost A B C L M N i) ∧
      log (n^3 / (4*exp 6)) ≤ GrowthFraction.entropy p + ∑ i, p i * log (cost A B C L M N i)

theorem nonnegative (x : τ → ℝ) (hx : x ∈ augmented A B C) (i : τ) : 0 ≤ x i := by
  obtain ⟨_,_,_,ha,rfl⟩ := hx
  exact mul_nonneg (GrowthFilter.nonneg A B C ha i) (exp_pos _).le

theorem interpolate (x : τ → ℝ) (hx : x ∈ augmented A B C)
    (y : τ → ℝ) (hy : y ∈ augmented A B C) :
    mix x y ∈ augmented A B C := by
  obtain ⟨u,s,hu,hs,rfl⟩ := hx
  obtain ⟨v,t,hv,ht,rfl⟩ := hy
  let w := fun i => (u i+v i)/2
  have hw (i) : 0 ≤ w i := div_nonneg (add_nonneg (hu i) (hv i)) (by norm_num)
  refine ⟨w,mix s t,hw,family_mix A B C hs ht,?_⟩
  have ha : avg A B C w = (avg A B C u + avg A B C v)/2 := by
    unfold avg w
    simp only [← mul_div_assoc,mul_add,sum_add_distrib,← sum_div]
    ring
  funext i
  unfold mix atten
  have he : exp (avg A B C u-u i) * exp (avg A B C v-v i) =
      exp (avg A B C w-w i)^2 := by
    rw [← exp_add,sq,← exp_add,ha]
    unfold w
    congr 1
    ring
  rw [mul_mul_mul_comm,he,sqrt_mul (mul_nonneg (GrowthFilter.nonneg A B C hs i)
    (GrowthFilter.nonneg A B C ht i)),sqrt_sq (exp_pos _).le]

theorem plain (x : τ → ℝ) (hx : x ∈ family A B C) : x ∈ augmented A B C := by
  exact ⟨0,x,fun _ => le_rfl,hx,by ext i; simp [atten,avg]⟩

theorem cap (hn : 0 < n) (p : τ → ℝ) (hp : ∑ i, p i = 1) (hp' : ∀ i, 0 ≤ p i)
    (ht : ∀ x ∈ augmented A B C, (∀ i, 0 < p i → 0 < x i) ∧
        log (n^3 / (4*exp 6)) ≤ GrowthFraction.entropy p + ∑ i, p i * log (x i))
    (j : τ) : n^3 * p j ≤ g j := by
  classical
  have hg : g ∈ family A B C := ⟨1,1,1,by simp,by simp,by simp,fun t =>
    (original A B C t).le⟩
  have hpos := (ht _ (plain A B C _ hg)).1
  let b := GrowthFraction.entropy p + ∑ i, p i * log (g i) - log (n^3/(4*exp 6))
  by_contra! h
  have hd : 0 < p j - g j/n^3 := by
    rw [sub_pos,div_lt_iff₀ (by positivity),mul_comm]
    exact h
  let s := (|b|+1)/(p j - g j/n^3)
  let u := fun i => if j=i then s else 0
  have hu (i) : 0 ≤ u i := by unfold u s; split <;> positivity
  have hl := (ht (atten A B C u g) ⟨u,g,hu,hg,rfl⟩).2
  have he (i) : p i * log (atten A B C u g i) =
      p i * log (g i) + p i * avg A B C u - p i*u i := by
    rcases (hp' i).eq_or_lt with h0|h0
    · simp [← h0]
    rw [atten,log_mul (hpos i h0).ne' (exp_pos _).ne',Real.log_exp]
    ring
  simp only [he,sum_sub_distrib,sum_add_distrib,← sum_mul,hp,one_mul] at hl
  have ha : avg A B C u = g j*s/n^3 := by simp [avg,u,mul_ite]
  have hb : (∑ i, p i * u i) = p j*s := by simp [u,mul_ite]
  rw [ha,hb] at hl
  have hs : (p j - g j/n^3)*s = |b|+1 := mul_div_cancel₀ _ hd.ne'
  rw [sub_mul,div_mul_eq_mul_div] at hs
  unfold b at *
  linarith only [hl,hs,le_abs_self (GrowthFraction.entropy p +
    (∑ i, p i * log (g i)) - log (n^3/(4*exp 6)))]

include hid in
theorem universal (hn : 0 < n) : ∃ p, Law A B C p := by
  have he : (augmented A B C).Nonempty :=
    ⟨_,plain A B C (cost A B C 1 1 1) ⟨1,1,1,by simp,by simp,by simp,fun _ => le_rfl⟩⟩
  have hh (x : τ → ℝ) (hx : x ∈ augmented A B C) : n^3/(4*exp 6) ≤ ∑ t, x t := by
    obtain ⟨u,y,hu,⟨P,E,F,hD,hE,hF,h⟩,rfl⟩ := hx
    exact (attenuated A B C P E F hid hD hE hF hn u hu).trans
      (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (h i) (exp_pos _).le))
  obtain ⟨p,hp,hq,hc⟩ := variational (augmented A B C) he (nonnegative A B C)
    (interpolate A B C) (by positivity) hh
  exact ⟨p,hp,fun t => ⟨hq t,cap A B C hn p hp hq hc t⟩,
    fun L M N hl hm hn => hc _ (plain A B C _ ⟨L,M,N,hl,hm,hn,fun _ => le_rfl⟩)⟩

#print axioms interpolate
#print axioms cap
#print axioms universal
end
end GrowthFusion.Filter
