import GrowthSeedSpread
import GrowthFusionFrame

/-! A bound on the bias of every exact cyclic equality protocol, using
only three chosen response rows and their spectral tails. -/
namespace GrowthSeed
open Matrix Finset
noncomputable section

variable {H A : Type} [Fintype H] [DecidableEq H] [Fintype A]
  {a : ℝ} {X Y Z : A → Matrix H H ℂ}

local notation "n" => (Fintype.card H : ℝ)

def Fourier (U : Matrix H H ℂ) : Prop :=
  Flat U ∧ ∀ i j, ∑ k, U i k * (starRingEnd ℂ) (U j k) =
    if i = j then (Fintype.card H:ℂ) else 0

def hats (X : A → Matrix H H ℂ) (i : H) (U : Matrix H H ℂ) :=
  scaled (row X U i) (fun _ => n)

omit [Fintype A] in
theorem Fourier.energy {U : Matrix H H ℂ} (hu : Fourier U) (i : H)
    (hx : ∀ s j, ‖X s i j‖ = 1) (s : A) :
    ∑ x, hats X i U s x ^ 2 ≤ 1 := by
  have he := GrowthFusion.square (χ := fun x j => U j x) id
    (fun j => X s i j) Function.injective_id hu.2
  have hm (x : H) : spec U (X s) i x =
      GrowthFusion.eval (fun x j => U j x) id (fun j => X s i j) x := by
    simp only [spec,GrowthFusion.eval,id_eq,Matrix.mul_apply,mul_comm]
  simp only [hats,scaled,row,hm,div_pow,← sum_div,he,hx,one_pow,sum_const,card_univ,
    nsmul_eq_mul,mul_one,← sq]
  exact div_self_le_one _

theorem uniform_cover (h : GrowthCircuit.Uniform a X Y Z) (i j k : H)
    {U V W : Matrix H H ℂ} (hu : Flat U) (hv : Flat V) (hw : Flat W) :
    Cover (fun _ => a*n^3) (hats X i U) (hats Y j V) (hats Z k W) := by
  have ht : Nonempty H := ⟨i⟩
  have hn : n ≠ 0 := by positivity
  have he := ((of_uniform h).fixed i j k hu hv hw).scale (fun _ => n) (fun _ => n)
    (fun _ => n) (fun _ => by positivity) (fun _ => by positivity) (fun _ => by positivity)
    (fun _ hh => (hn hh).elim) (fun _ hh => (hn hh).elim) (fun _ hh => (hn hh).elim)
  simpa only [Complex.norm_real,Real.norm_of_nonneg h.1.le,
    hats,show n*(n*n) = n^3 by ring] using he

theorem uniform_tail (h : GrowthCircuit.Uniform a X Y Z) (i j k : H)
    {U V W : Matrix H H ℂ} (hu : Fourier U) (hv : Fourier V) (hw : Fourier W)
    (P Q R : A → Finset H) (d e : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hp : ∀ s, ((P s).card : ℝ) ≤ d) (hq : ∀ s, ((Q s).card : ℝ) ≤ d)
    (hr : ∀ s, ((R s).card : ℝ) ≤ d)
    (hx : ∀ s, (∑ x, hats X i U s x) ≤ (∑ x ∈ P s, hats X i U s x) + e)
    (hy : ∀ s, (∑ x, hats Y j V s x) ≤ (∑ x ∈ Q s, hats Y j V s x) + e)
    (hz : ∀ s, (∑ x, hats Z k W s x) ≤ (∑ x ∈ R s, hats Z k W s x) + e) :
    n^3 ≤ (Fintype.card A:ℝ) * d^3 +
      (Fintype.card A * a) * n^3 * ((Real.sqrt d + e)^3-(Real.sqrt d)^3) := by
  have ht := (uniform_cover h i j k hu.1 hv.1 hw.1).tail P Q R d (Real.sqrt d) e hd he
    (bounded_of_square _ _ _ hp (hu.energy i (fun s => h.2.2.1 s i)) hx)
    (bounded_of_square _ _ _ hq (hv.energy j (fun s => h.2.2.2.1 s j)) hy)
    (bounded_of_square _ _ _ hr (hw.energy k (fun s => h.2.2.2.2.1 s k)) hz)
  simpa only [vol,show n*(n*n) = n^3 by ring,sum_const,card_univ,nsmul_eq_mul,
    mul_assoc] using ht

theorem uniform_support (h : GrowthCircuit.Uniform a X Y Z) (i j k : H)
    {U V W : Matrix H H ℂ} (hu : Flat U) (hv : Flat V) (hw : Flat W)
    (P Q R : A → Finset H)
    (hx : ∀ s x, x ∉ P s → (X s * U) i x = 0)
    (hy : ∀ s x, x ∉ Q s → (Y s * V) j x = 0)
    (hz : ∀ s x, x ∉ R s → (Z s * W) k x = 0) :
    (Fintype.card H)^3 ≤ ∑ s, (P s).card * ((Q s).card * (R s).card) := by
  have ht := ((of_uniform h).fixed i j k hu hv hw).support P Q R
    (fun s x hx' => by simp [row,spec,hx s x hx'])
    (fun s x hy' => by simp [row,spec,hy s x hy'])
    (fun s x hz' => by simp [row,spec,hz s x hz'])
  rw [vol,show n*(n*n) = n^3 by ring] at ht
  exact_mod_cast ht

#print axioms uniform_tail
#print axioms uniform_support
end
end GrowthSeed
