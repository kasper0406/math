import GrowthSeedRows
import Mathlib.Analysis.MeanInequalities

/-! Any fractional sparsity order p between zero and one can be
combined with the single total Euclidean price. -/
namespace GrowthSeed
open Matrix Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {A I J K : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype K]
  {c : A → ℝ} {X : A → I → ℝ} {Y : A → J → ℝ} {Z : A → K → ℝ}

def loss (P : A → Finset I) (Q : A → Finset J) (R : A → Finset K)
    (X : A → I → ℝ) (Y : A → J → ℝ) (Z : A → K → ℝ) (p : ℝ) (s : A) :=
  total (X s) p * (total (Y s) p * total (Z s) p) -
        kept (X s) (P s) p * (kept (Y s) (Q s) p * kept (Z s) (R s) p)

def heads (P : A → Finset I) (Q : A → Finset J) (R : A → Finset K) :=
  ∑ s, (P s).card * ((Q s).card * ((R s).card:ℝ))

theorem Cover.loss_nonneg (h : Cover c X Y Z) (p : ℝ)
    (P : A → Finset I) (Q : A → Finset J) (R : A → Finset K) (s : A) :
    0 ≤ loss P Q R X Y Z p s := by
  have hh {B : Type} [Fintype B] (f : B → ℝ) (S : Finset B) (hf : ∀ i, 0 ≤ f i) :
      0 ≤ kept f S p ∧ kept f S p ≤ total f p :=
    ⟨sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _,
      sum_le_univ_sum_of_nonneg fun i => Real.rpow_nonneg (hf i) _⟩
  obtain ⟨hx,ha⟩ := hh _ (P s) (h.hx s)
  obtain ⟨hy,hb⟩ := hh _ (Q s) (h.hy s)
  obtain ⟨hz,hc⟩ := hh _ (R s) (h.hz s)
  exact sub_nonneg.mpr (mul_le_mul ha (mul_le_mul hb hc hz (hy.trans hb))
    (mul_nonneg hy hz) (hx.trans ha))

theorem holder (f g : A → ℝ) (hf : ∀ s, 0 ≤ f s) (hg : ∀ s, 0 ≤ g s)
    (p : ℝ) (hp : 0 < p) (h1 : p < 1) :
    ∑ s, f s ^ p * g s ≤ (∑ s, f s)^p * (∑ s, g s ^ (1-p)⁻¹)^(1-p) := by
  have hh : Real.HolderConjugate p⁻¹ (1-p)⁻¹ :=
    ⟨by rw [inv_inv,inv_inv,inv_one]; ring,inv_pos.mpr hp,inv_pos.mpr (sub_pos.mpr h1)⟩
  have he := Real.inner_le_Lp_mul_Lq_of_nonneg univ (f := fun s => f s ^ p) (g := g)
    hh (fun s _ => Real.rpow_nonneg (hf s) p) (fun s _ => hg s)
  simpa only [Real.rpow_rpow_inv (hf _) hp.ne',one_div,inv_inv] using he

theorem Cover.spread (h : Cover c X Y Z) (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (P : A → Finset I) (Q : A → Finset J) (R : A → Finset K) :
    vol I J K ≤ heads P Q R +
      (∑ s, c s)^p * (∑ s, loss P Q R X Y Z p s ^ (1-p)⁻¹)^(1-p) := by
  have hh := h.residual p hp hp1.le P Q R
  rw [sum_add_distrib] at hh
  exact hh.trans (add_le_add_right
    (holder c _ h.hc (h.loss_nonneg p P Q R) p hp hp1) _)

variable {𝕜 H : Type} [RCLike 𝕜] [Fintype H] [DecidableEq H]

/-- Sharp clipped bound for original Euclidean cost, in any flat
coordinate tests with normalization d. For a complex Hadamard matrix
take d equal to the square root of the side. -/
theorem formula (B C D : A → Matrix H H 𝕜) (hid : ∑ s, GrowthExact.term (B s) (C s) (D s) = 1)
    {U V W : H → Matrix H H 𝕜} (hu : ∀ i, Flat (U i)) (hv : ∀ i, Flat (V i))
    (hw : ∀ i, Flat (W i)) (d : ℝ) (hd : 0 < d)
    (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (P Q R : A → Finset (H × H)) :
    (Fintype.card H : ℝ)^6 ≤ heads P Q R +
      (d^3 * GrowthCircuit.price B C D)^p *
      (∑ s, loss P Q R (unit B U d) (unit C V d) (unit D W d) p s ^ (1-p)⁻¹)^(1-p) := by
  have ht := ((of_formula B C D hid).normalized hu hv hw d hd).spread p hp hp1 P Q R
  simp only [vol,Fintype.card_prod,Nat.cast_mul,norm_one,one_mul,← mul_sum,
    cost] at ht
  exact le_trans (le_of_eq (by ring)) ht

#print axioms formula
end
end GrowthSeed
