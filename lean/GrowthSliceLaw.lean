import GrowthSliceRank
import GrowthRecord

/-! One law on an arbitrary bilinear resolution of the identity.
It satisfies both span bounds, pointwise costs and all filters. -/
namespace GrowthSlice
open Matrix GrowthTriple GrowthExact GrowthFraction Finset Real
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "V" => Matrix ι Unit ℂ
local notation "U" => Matrix ι ι ℂ
local notation "I" => ι × ι
local notation "T" => τ × ι × ι
variable (x y : τ → Matrix ι Unit ℂ) (L M : Matrix ι ι ℂ)
  (hid : ∑ t, x t * (y t)ᵀ = 1)
local notation "g" => (fun t => ‖x t‖ * ‖y t‖)

def Full (p : τ → ℝ) : Prop :=
  Law x y p ∧ ∀ S : Finset τ, n * ∑ t ∈ S, p t ≤ dim (fun t => vec (x t)) S ∧
    n * ∑ t ∈ S, p t ≤ dim (fun t => vec (y t)) S

open GrowthRecord

omit [Fintype τ] in
theorem prices (q : T → ℝ) (hn : 0 < n)
    (hc : ∀ t : T, n^3 * q t ≤ growth (lhs x t) (rhs y t) (out t)) (t : τ) :
    n * mass q t ≤ g t := by
  have hh := sum_le_sum (s:=univ) (fun (u : I) _ => hc (t,u))
  simp only [price,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,
    Nat.cast_mul] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  unfold GrowthRecord.mass
  convert hh using 1 <;> ring

theorem filters (q : T → ℝ) (hn : 0 < n)
    (hw : GrowthFusion.Filter.Witness (lhs x) (rhs y) out q (log (n^3/constant)))
    (hl : ‖L.det‖ = 1) (hm : ‖M.det‖ = 1) :
    (∀ t, 0 < mass q t → 0 < cost x y L M t) ∧
    log (n/constant) ≤ entropy (mass q) + ∑ t, mass q t * log (cost x y L M t) := by
  obtain ⟨he,h⟩ := hw.2.2 (1 ⊗ₖ L) (M ⊗ₖ 1) 1
    (by simp [det_kronecker,norm_pow,hl]) (by simp [det_kronecker,norm_pow,hm]) (by simp)
  simp_rw [filtered] at he h
  have hs := discard q hw.1 hw.2.1
  rw [Fintype.card_prod,Nat.cast_mul,log_mul hn.ne' hn.ne'] at hs
  rw [moment q (fun t => log (cost x y L M t)),log_div (by positivity) constant_pos.ne',
    log_pow,Nat.cast_ofNat] at h
  refine ⟨projects q he,?_⟩
  rw [log_div hn.ne' constant_pos.ne']
  linarith

include hid in
theorem universal (hn : 0 < n) : ∃ p, Full x y p := by
  obtain ⟨q,hw,hc,hd⟩ := GrowthFusion.Filter.combined _ _ _ (lift_exact x y hid) hn
  refine ⟨mass q,⟨total q hw.1,fun t => ⟨nonneg q hw.2.1 t,prices x y q hn hc t⟩,
    fun L M => filters x y L M q hn hw⟩,fun S => ?_⟩
  have ht : ∑ u ∈ fiber S, q u = ∑ t ∈ S, mass q t := by
    rw [fiber,Finset.sum_product]
    rfl
  have ha := (hd (fiber S)).1.trans (dim_left x S)
  have hb := (hd (fiber S)).2.1.trans (dim_right y S)
  rw [ht,sq,mul_assoc] at ha hb
  exact ⟨le_of_mul_le_mul_left ha hn,le_of_mul_le_mul_left hb hn⟩

theorem point {p : τ → ℝ} (hp : Full x y p) (t : τ) : n * p t ≤ 1 := by
  have hh := (hp.2 {t}).1.trans (GrowthFraction.card _ _)
  simpa using hh

#print axioms prices
#print axioms filters
#print axioms universal
#print axioms point
end
end GrowthSlice
