import GrowthMask

/-! Approximation of two responses by an arbitrary joint labelled phase.
The third response has no structure assumption. -/
namespace GrowthMask
open Finset Matrix GrowthSeed
noncomputable section

variable {H G : Type} [Fintype H] [DecidableEq H] [Fintype G] [AddCommGroup G]
    {χ : G → G → ℂ} {a ε : ℝ} {w : G → ℂ}
    {X Y Z : G → Matrix H H ℂ} {x y z : H → H → G}

local notation "S" => (Fintype.card G:ℝ)

def PairNear (X Y : G → Matrix H H ℂ) (χ : G → G → ℂ) (w : G → ℂ)
    (x y : H → H → G) (ε : ℝ) : Prop :=
  ∀ i j m o, ∃ d : ℂ, ‖d‖ = 1 ∧
    ∑ s, ‖X s i m * Y s j o - d * (w s * χ (x i m + y j o) s)‖ ≤ S * ε

omit [Fintype H] in
theorem PairNear.gap (hn : PairNear X Y χ w x y ε) (h : GrowthCircuit.Uniform a X Y Z) :
    PairGap χ (fun k l s => w s * Z s k l) x y (a⁻¹-S*ε) (S*ε) := by
  intro i j k l m o
  let f s := X s i m * (Y s j o * Z s k l)
  let t s := w s * Z s k l * χ (x i m + y j o) s
  obtain ⟨d,hd,he⟩ := hn i j m o
  have ht (s) : ‖f s - d*t s‖ = ‖X s i m * Y s j o - d * (w s * χ (x i m + y j o) s)‖ := by
    have hu : f s - d*t s =
        (X s i m * Y s j o - d * (w s * χ (x i m + y j o) s))*Z s k l := by
      unfold f t
      ring
    rw [hu,norm_mul,h.2.2.2.2.1,mul_one]
  have hu : |‖∑ s, f s‖ - ‖FourierSum χ (fun s => w s * Z s k l) (x i m + y j o)‖| ≤
      S*ε := by
    have hh := (abs_norm_sub_norm_le (∑ s, f s) (∑ s, d * t s)).trans
      (by
        rw [← sum_sub_distrib]
        exact (norm_sum_le _ _).trans ((sum_congr rfl fun s _ => ht s).trans_le he) :
        ‖(∑ s, f s)-(∑ s, d*t s)‖ ≤ S*ε)
    rwa [← mul_sum,norm_mul,hd,one_mul] at hh
  have hs : a * ‖∑ s, f s‖ = if i=l ∧ j=m ∧ k=o then 1 else 0 := by
    simpa only [f,norm_mul,Complex.norm_real,Real.norm_of_nonneg h.1.le,apply_ite norm,
      norm_one,norm_zero] using congrArg norm (h.game i j k l m o)
  constructor
  · intro hm
    rw [ite_eq_left hm] at hs
    have hh : ‖∑ s, f s‖ = a⁻¹ := by rw [← one_div,eq_div_iff h.1.ne',mul_comm,hs]
    rw [hh] at hu
    linarith [(abs_le.mp hu).2]
  · intro hm
    rw [ite_eq_right hm] at hs
    rw [(mul_eq_zero.mp hs).resolve_left h.1.ne'] at hu
    linarith [(abs_le.mp hu).1]

variable [DecidableEq G]

omit [DecidableEq H] [DecidableEq G] in
theorem rescale (hb : 2*ε < (S*a)⁻¹) (ha : 0 < a) :
    S*ε < a⁻¹-S*ε ∧
    ((Fintype.card H:ℝ)^3 * (a⁻¹-S*ε)^2 ≤ S^3 →
      (Fintype.card H:ℝ)^3 * ((S*a)⁻¹-ε)^2 ≤ S) := by
  have he : S*(S*a)⁻¹ = a⁻¹ := by field_simp
  have hh := mul_lt_mul_of_pos_left hb (show 0 < S by positivity)
  rw [he] at hh
  refine ⟨by linarith,?_⟩
  intro hp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < S by positivity))
  rw [← he,← mul_sub,mul_pow] at hp
  convert hp using 1 <;> ring

theorem PairNear.bound (hn : PairNear X Y χ w x y ε) (h : GrowthCircuit.Uniform a X Y Z)
    (hf : GrowthFusion.Frame χ) (hw : ∀ s, ‖w s‖ = 1)
    (he : 0 ≤ ε) (hb : 2*ε < (S*a)⁻¹) :
    (Fintype.card H:ℝ)^3 * ((S*a)⁻¹-ε)^2 ≤ S := by
  obtain ⟨ht,hh⟩ := rescale (H:=H) hb h.1
  exact hh ((hn.gap h).bound hf (by simp [hw,h.2.2.2.2.1]) ht (by positivity))

theorem robust (hn : Near X Y Z χ w x y z ε) (h : GrowthCircuit.Uniform a X Y Z)
    (hf : GrowthFusion.Frame χ) (hw : ∀ s, ‖w s‖ = 1)
    (he : 0 ≤ ε) (hb : 2*ε < (S*a)⁻¹) :
    (Fintype.card H:ℝ)^3 * ((S*a)⁻¹-ε)^2 ≤ S := by
  obtain ⟨ht,hh⟩ := rescale (H:=H) hb h.1
  exact hh (any_mask (hn.gap h) hf hw ht (by positivity))

theorem exact (hm : Labels X Y Z χ w) (h : GrowthCircuit.Uniform a X Y Z)
    (hf : GrowthFusion.Frame χ) (hw : ∀ s, ‖w s‖ = 1) :
    (Fintype.card H:ℝ)^3 * ((S*a)⁻¹)^2 ≤ S := by
  have hn : Near X Y Z χ w hm.x hm.y hm.z 0 := by
    intro i j k l m o
    obtain ⟨d,hd,ht⟩ := hm.factors i j k l m o
    exact ⟨d,hd,by simp [ht]⟩
  have ha := h.1
  simpa only [sub_zero] using robust hn h hf hw le_rfl (by rw [mul_zero]; positivity)

#print axioms PairNear.bound
#print axioms robust
#print axioms exact
end
end GrowthMask
