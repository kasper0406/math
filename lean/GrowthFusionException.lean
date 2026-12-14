import GrowthFusionGeometry
import GrowthFusionReplace

/-! A logarithmic growth penalty with exceptions charged to whole
groups after cancellations, and to individual labels. -/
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

variable {κ : Type} [Fintype κ] (w : κ → ℝ)
  (hw : ∀ i, 0 ≤ w i) (hu : ∑ i, w i = 1)
  (f : κ → τ → ℝ) (hf : ∀ i, Test A B C (f i))

omit [DecidableEq ι] [Fintype ι] in
theorem debit {p : τ → ℝ} {a : ℝ} (hc : ∀ s, a * ∑ t ∈ fiber s, p t ≤ B0 s)
    (ρ : σ → ℝ) (hr : ∀ s, 0 ≤ ρ s) :
    a * ∑ t, p t * ρ (P t) ≤ ∑ s, B0 s * ρ s := by
  have he : ∑ t, p t * ρ (P t) = ∑ s, (∑ t ∈ fiber s, p t) * ρ s := by
    simp only [sum_filter,sum_mul,ite_mul,zero_mul]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun s t => if P t=s then p t*ρ s else 0)]
    simp
  rw [he,mul_sum]
  exact sum_le_sum fun s _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hc s) (hr s)

include hid hw hu hf in
theorem obstruction (hR : Response A B C P B0) (hn : 0 < n)
    (d : ℝ) (ρ : σ → ℝ) (hr : ∀ s, 0 ≤ ρ s) (e : τ → ℝ) (he : ∀ t, 0 ≤ e t)
    (hd : ∀ t, 0 < g t → d ≤ (∑ i, w i * f i t) + ρ (P t) + e t) :
    log (n^3 / (12*exp 7)) + d ≤ log (∑ t, g t) +
      ((∑ s, B0 s * ρ s) + ∑ t, 3*g t * e t)/n^3 := by
  obtain ⟨p,hp,hc,hb⟩ := grouped A B C hid P B0 hR hn
  have ho := (hp.2.2 1 1 1 (by simp) (by simp) (by simp)).1
  simp only [original] at ho
  have hl := average A B C hp w hw hu f hf
  have hh : d ≤ ∑ t, p t * ((∑ i, w i*f i t) + ρ (P t) + e t) := by
    calc
      d = ∑ t, p t*d := by rw [← sum_mul,hp.1,one_mul]
      _ ≤ _ := sum_le_sum fun t _ => by
        rcases (hp.2.1 t).eq_or_lt with h|h
        · rw [← h,zero_mul,zero_mul]
        exact mul_le_mul_of_nonneg_left (hd t (ho t h)) h.le
  have h1 := debit P B0 hb ρ hr
  have h2 : n^3 * ∑ t, p t*e t ≤ ∑ t, 3*g t*e t := by
    rw [mul_sum]
    exact sum_le_sum fun t _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hc t) (he t)
  have h3 := add_le_add h1 h2
  rw [← mul_add,mul_comm,← le_div_iff₀ (by positivity : 0 < n^3)] at h3
  simp only [mul_add,sum_add_distrib] at hh
  linarith only [hl,hh,h3]

include hid hw hu hf in
theorem by_replacement {η : Type} (A' B' C' : η → Matrix ι ι ℂ) (T : σ → Finset η)
    (he : ∀ s, ∑ t ∈ fiber s, term (A t) (B t) (C t) =
       ∑ t ∈ T s, term (A' t) (B' t) (C' t)) (hn : 0 < n)
    (d : ℝ) (ρ : σ → ℝ) (hr : ∀ s, 0 ≤ ρ s)
    (hd : ∀ t, 0 < g t → d ≤ (∑ i, w i * f i t) + ρ (P t)) :
    log (n^3 / (12*exp 7)) + d ≤ log (∑ t, g t) +
      (∑ s, (∑ t ∈ T s, growth (A' t) (B' t) (C' t)) * ρ s)/n^3 := by
  simpa only [Pi.zero_apply,mul_zero,sum_const_zero,add_zero] using
    obstruction A B C hid P _ w hw hu f hf (replacement A B C P A' B' C' T he)
      hn d ρ hr 0 (fun _ => le_rfl) (fun t ht => by simpa using hd t ht)

#print axioms obstruction
#print axioms by_replacement
end
end GrowthFusion.Filter
