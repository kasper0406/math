import GrowthFusionDiscount

/-! Simultaneous probabilities respecting cancellations in a partition. -/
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

variable {σ : Type} [Fintype σ] [DecidableEq σ] (P : τ → σ) (B0 : σ → ℝ)
local notation "fiber" => (fun s => univ.filter (fun t => P t = s))


def packed : Set (τ → ℝ) :=
  {y | ∃ u w x, (∀ t, 0 ≤ u t) ∧ (∀ s, 0 ≤ w s) ∧ x ∈ family A B C ∧
    y = discount A B C P B0 u w x}

def Witness (p : τ → ℝ) (b : ℝ) : Prop :=
  (∑ t, p t) = 1 ∧ (∀ t, 0 ≤ p t) ∧
    ∀ L M N : U, ‖L.det‖ = 1 → ‖M.det‖ = 1 → ‖N.det‖ = 1 →
      (∀ i, 0 < p i → 0 < cost A B C L M N i) ∧
      b ≤ GrowthFraction.entropy p + ∑ i, p i * log (cost A B C L M N i)

omit [DecidableEq σ] in
theorem pack_mix (x : τ → ℝ) (hx : x ∈ packed A B C P B0)
    (y : τ → ℝ) (hy : y ∈ packed A B C P B0) :
    mix x y ∈ packed A B C P B0 := by
  obtain ⟨u,i,s,hu,hi,hs,rfl⟩ := hx
  obtain ⟨v,j,t,hv,hj,ht,rfl⟩ := hy
  let w := fun k => (u k+v k)/2
  let l := fun k => (i k+j k)/2
  have hw (k) : 0 ≤ w k := div_nonneg (add_nonneg (hu k) (hv k)) (by norm_num)
  have hl (k) : 0 ≤ l k := div_nonneg (add_nonneg (hi k) (hj k)) (by norm_num)
  refine ⟨w,l,mix s t,hw,hl,family_mix A B C hs ht,?_⟩
  have ha : budget A B C B0 w l = (budget A B C B0 u i + budget A B C B0 v j)/2 := by
    unfold budget w l
    simp only [← mul_div_assoc,mul_add,sum_add_distrib,← sum_div]
    ring
  funext k
  unfold mix discount
  have he : exp (budget A B C B0 u i-i (P k)-u k) * exp (budget A B C B0 v j-j (P k)-v k) =
      exp (budget A B C B0 w l-l (P k)-w k)^2 := by
    rw [← exp_add,sq,← exp_add,ha]
    unfold w l
    congr 1
    ring
  rw [mul_mul_mul_comm,he,sqrt_mul (mul_nonneg (GrowthFilter.nonneg A B C hs k)
    (GrowthFilter.nonneg A B C ht k)),sqrt_sq (exp_pos _).le]

omit [DecidableEq σ] in
theorem plain_pack (x : τ → ℝ) (hx : x ∈ family A B C) : x ∈ packed A B C P B0 := by
  exact ⟨0,0,x,fun _ => le_rfl,fun _ => le_rfl,hx,by ext k; simp [discount,budget]⟩

omit [DecidableEq σ] in
theorem pack_dual (p : τ → ℝ) (hp : ∑ i, p i = 1) (hp' : ∀ i, 0 ≤ p i)
    {k : ℝ} (ht : ∀ x ∈ packed A B C P B0, (∀ i, 0 < p i → 0 < x i) ∧
        k ≤ GrowthFraction.entropy p + ∑ i, p i * log (x i))
    (u : τ → ℝ) (hu : ∀ t, 0 ≤ u t) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) :
    ∑ i, p i*(w (P i)+u i) ≤ budget A B C B0 u w := by
  have hg : g ∈ family A B C := ⟨1,1,1,by simp,by simp,by simp,fun t =>
    (original A B C t).le⟩
  have hpos := (ht _ (plain_pack A B C P B0 _ hg)).1
  let b := GrowthFraction.entropy p + ∑ i, p i * log (g i) - k
  by_contra! h
  have hd := sub_pos.mpr h
  let s := (|b|+1)/((∑ i, p i*(w (P i)+u i)) - budget A B C B0 u w)
  have hs : 0 ≤ s := div_nonneg (by positivity) hd.le
  let u' := fun t => s*u t
  let w' := fun i => s*w i
  have h1 : budget A B C B0 u' w' = s*budget A B C B0 u w := by
    simp only [budget,u',w',mul_left_comm (3*g _) s,mul_left_comm (B0 _) s,
      ← mul_sum,← mul_add,mul_div_assoc]
  have hl := (ht (discount A B C P B0 u' w' g) ⟨u',w',g,fun i => mul_nonneg hs (hu i),
    fun i => mul_nonneg hs (hw i),hg,rfl⟩).2
  have he (i) : p i * log (discount A B C P B0 u' w' g i) =
      p i * log (g i) + p i * (s * budget A B C B0 u w) - s*(p i*(w (P i)+u i)) := by
    rcases (hp' i).eq_or_lt with h0|h0
    · simp [← h0]
    rw [discount,log_mul (hpos i h0).ne' (exp_pos _).ne',Real.log_exp,h1]
    unfold u' w'
    ring
  simp only [he,sum_sub_distrib,sum_add_distrib,← sum_mul,hp,one_mul,← mul_sum] at hl
  have h2 : s*((∑ i, p i*(w (P i)+u i)) - budget A B C B0 u w) = |b|+1 :=
    div_mul_cancel₀ _ hd.ne'
  rw [mul_sub] at h2
  have h3 := le_abs_self b
  unfold b at h2 h3
  linarith only [hl,h2,h3]

include hid in
theorem grouped (hr : Response A B C P B0) (hn : 0 < n) :
    ∃ p, Witness A B C p (log (n^3/(12*exp 7))) ∧ (∀ t, n^3 * p t ≤ 3*g t) ∧
      ∀ s, n^3 * ∑ t ∈ fiber s, p t ≤ B0 s := by
  classical
  have he : (packed A B C P B0).Nonempty :=
    ⟨_,plain_pack A B C P B0 (cost A B C 1 1 1) ⟨1,1,1,by simp,by simp,by simp,fun _ => le_rfl⟩⟩
  have h0 (x : τ → ℝ) (hx : x ∈ packed A B C P B0) (i : τ) : 0 ≤ x i := by
    obtain ⟨_,_,_,_,_,ha,rfl⟩ := hx
    exact mul_nonneg (GrowthFilter.nonneg A B C ha i) (exp_pos _).le
  have hh (x : τ → ℝ) (hx : x ∈ packed A B C P B0) : n^3/(12*exp 7) ≤ ∑ t, x t := by
    obtain ⟨u,w,y,hu,hw,⟨O,E,F,hD,hE,hF,h⟩,rfl⟩ := hx
    exact (discounted A B C O E F hid P B0 hr hD hE hF hn u hu w hw).trans
      (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (h i) (exp_pos _).le))
  obtain ⟨p,hp,hq,hc⟩ := variational (packed A B C P B0) he h0
    (pack_mix A B C P B0) (by positivity) hh
  refine ⟨p,⟨hp,hq,fun L M N hl hm hn => hc _
    (plain_pack A B C P B0 _ ⟨L,M,N,hl,hm,hn,fun _ => le_rfl⟩)⟩,?_,?_⟩
  · intro j
    have hu := pack_dual A B C P B0 p hp hq hc (fun i => if i=j then 1 else 0)
      (fun i => by split <;> simp) 0 (fun _ => le_rfl)
    rw [mul_comm,← le_div_iff₀ (by positivity : 0 < n^3)]
    simpa [budget,mul_ite] using hu
  · intro j
    have hu := pack_dual A B C P B0 p hp hq hc 0 (fun _ => le_rfl)
      (fun i => if i=j then 1 else 0) (fun i => by split <;> simp)
    rw [mul_comm,← le_div_iff₀ (by positivity : 0 < n^3)]
    simpa [budget,mul_ite,sum_filter] using hu

#print axioms pack_dual
#print axioms grouped
end
end GrowthFusion.Filter
