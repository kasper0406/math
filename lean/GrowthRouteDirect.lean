import GrowthRouteComplex

/-! The 5b Fourier substitution of OpenAI, Proposition 3.1, with batches
confined to a single unit-phase interpolation value per batch. -/
namespace GrowthRoute.Direct
open Matrix Finset GrowthShared
open GrowthRoute.Digits (digit read_digit rot rot_apply rot_le)
open scoped Matrix.Norms.Frobenius
noncomputable section

abbrev W (q b : ℕ) := Fin q → Fin b
abbrev Pts (q b : ℕ) := W q b × W q b × W q b
abbrev Output (q b : ℕ) := Out ℂ (W q b) (W q b)

variable {q d b : ℕ} [NeZero b]

/-- Zero-based coordinates. OpenAI's original labels are these digits plus one. -/
def freq (h : W q b) (p : Pts q b) (l : Fin q) : ℤ :=
  (p.2.1 l).val - (p.2.2 l).val + 2 * ((p.1 l).val - (h l).val : ℤ)

def degree (h : W q b) (p : Pts q b) : ℤ :=
  ∑ l, (((p.1 l).val - (h l).val : ℤ)^2 + ((h l).val+1 : ℤ)*freq h p l)

def coeff (z : Fin q → ℂ) (u : ℂ) (h : W q b) (p : Pts q b) : ℂ :=
  (∏ l, z l ^ freq h p l) * u ^ degree h p

def label (h : W q d) : W q b := fun l => digit b (h l).val

def point (h x : W q d) (p : W q d × W q d × W q d) : Pts q b :=
  let j := p.2.1
  let k := fun l => (4:ℤ)*d + (p.2.2 l).val
  let i := fun l => k l - 2 * ((j l).val - (h l).val : ℤ) + (x l).val - (p.1 l).val
  (label j, fun l => digit b (i l),fun l => digit b (k l))

theorem label_read (hb : 8*d ≤ b) (h : W q d) (l : Fin q) :
    (((label (b:=b) h) l).val : ℤ) = (h l).val := read_digit _ (by omega)

theorem label_inj (hb : 8*d ≤ b) :
    Function.Injective (label (b:=b) (d:=d) (q:=q)) := by
  intro h h' he
  funext l
  have ha := congrArg (fun w : W q b => ((w l).val : ℤ)) he
  apply Fin.ext
  simpa [label_read hb] using ha

theorem read_k (hb : 8*d ≤ b) (h x : W q d) (p : W q d × W q d × W q d) (l : Fin q) :
    (((point (b:=b) h x p).2.2 l).val : ℤ) = 4*(d:ℤ) + (p.2.2 l).val :=
  read_digit _ (by dsimp; omega)

theorem read_i (hb : 8*d ≤ b) (h x : W q d) (p : W q d × W q d × W q d) (l : Fin q) :
    (((point (b:=b) h x p).2.1 l).val : ℤ) =
    4*(d:ℤ) + (p.2.2 l).val - 2 * ((p.2.1 l).val - (h l).val : ℤ) +
      (x l).val - (p.1 l).val :=
  read_digit _ (by dsimp; omega)

theorem freq_read (hb : 8*d ≤ b) (h x : W q d) (p : W q d × W q d × W q d) (l : Fin q) :
    freq (label (b:=b) h) (point h x p) l = (x l).val - (p.1 l).val := by
  unfold freq
  rw [read_k hb,read_i hb,label_read hb]
  have he : (point (b:=b) h x p).1 = label p.2.1 := rfl
  rw [he,label_read hb]
  ring

def probe (q : ℕ) (hb : 8*d ≤ b) :
    Probe (fun (_ : Unit) (_ : W q d) => univ) (W q d) (W q d × W q d) (W q b) (W q b) where
  label := fun _ => label
  point := fun _ => point
  label_inj := fun _ => label_inj hb
  point_inj := by
    intro _ h x p _ p' _ he
    apply Prod.ext
    · funext l
      have hh := congrArg (fun z => freq (label (b:=b) h) z l) he
      simp only [freq_read hb] at hh
      exact Fin.ext (by omega)
    apply Prod.ext
    · exact label_inj hb (show label (b:=b) p.2.1 = label p'.2.1 from congrArg Prod.fst he)
    · funext l
      have hh := congrArg (fun z : Pts q b => ((z.2.2 l).val : ℤ)) he
      apply Fin.ext
      simpa [read_k hb] using hh

def phase (z : Fin q → ℂ) (x : W q d) := ∏ l, z l ^ (x l).val

theorem phase_unit (z : Fin q → ℂ) (hz : ∀ l, ‖z l‖ = 1) (x : W q d) : ‖phase z x‖ = 1 := by
  simp [phase,norm_prod,hz]

theorem coeff_point (hb : 8*d ≤ b) (h x : W q d) (p : W q d × W q d × W q d)
    (z : Fin q → ℂ) (hz : ∀ l, ‖z l‖ = 1) (u : ℂ) :
    coeff z u (label (b:=b) h) (point h x p) =
      (phase z x * star (phase z p.1)) * u^degree (label (b:=b) h) (point h x p) := by
  have he : star (phase z p.1) = (phase z p.1)⁻¹ :=
    (Complex.inv_eq_conj (phase_unit z hz p.1)).symm
  rw [he, ← div_eq_mul_inv,phase,phase, ← prod_div_distrib,coeff]
  congr 1
  refine prod_congr rfl fun l _ => ?_
  have h0 : z l ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  rw [freq_read hb,zpow_sub₀ h0,zpow_natCast,zpow_natCast]

variable {τ β ρ : Type} [Fintype τ] [Fintype β] [Fintype ρ]

def mix (d : ℕ) (z : τ → Fin q → ℂ) (g : τ → ℂ) : Matrix (W q d) (W q d) ℂ :=
  (Matrix.of fun (x : W q d) t => rot (∑ s, g s) * g t * phase (z t) x) *
  (Matrix.of fun t (y : W q d) => star (phase (z t) y))

theorem mix_entry (z : τ → Fin q → ℂ) (g : τ → ℂ) (x y : W q d) :
    mix d z g x y = rot (∑ s, g s) * ∑ t, g t * (phase (z t) x * star (phase (z t) y)) := by
  simp only [mix,Matrix.mul_apply,Matrix.of_apply,mul_sum,mul_assoc]

theorem mix_lower (z : τ → Fin q → ℂ) (hz : ∀ t l, ‖z t l‖ = 1) (g : τ → ℂ) :
    ((d:ℝ)^q * ‖∑ t, g t‖)^2 ≤ Fintype.card τ * ‖mix d z g‖^2 := by
  have hd (x : W q d) : mix d z g x x = ‖∑ t, g t‖ := by
    rw [mix_entry]
    have he (t : τ) : phase (z t) x * star (phase (z t) x) = 1 := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_unit _ (hz t)]
      norm_num
    simp only [he,mul_one,rot_apply]
  have hr : (mix d z g).rank ≤ Fintype.card τ :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  have ht : (d:ℝ)^q * ‖∑ t, g t‖ ≤ RCLike.re (mix d z g).trace := by
    simp [Matrix.trace,hd,W]
    rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.ofReal_re]
  exact (GrowthSpreadNext.trace_rank _ (by positivity) ht).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (sq_nonneg _))

theorem sees (hb : 8*d ≤ b) (z : τ → Fin q → ℂ) (hz : ∀ t l, ‖z t l‖ = 1)
    (u : ℂ) (hu : ‖u‖ = 1) (g : τ → ℂ) (v : ρ → Output q b)
    (he : ∀ h p, entry v h p = ∑ t, g t * coeff (z t) u h p) :
    Sees (probe q hb) (mix d z g) v 1 := by
  intro _ a x y _ k
  rw [he,mix_entry,one_pow,one_mul]
  simp only [probe,coeff_point hb _ _ _ _ (hz _) u,← mul_assoc,← sum_mul,norm_mul,
    norm_zpow,hu,_root_.one_zpow,mul_one]
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_of_le_one_left (norm_nonneg _) (rot_le _)

theorem one [NeZero d] (hb : 8*d ≤ b) (z : τ → Fin q → ℂ) (hz : ∀ t l, ‖z t l‖ = 1)
    (u : ℂ) (hu : ‖u‖ = 1) (g : τ → ℂ) (v : ρ → Output q b)
    (he : ∀ h p, entry v h p = ∑ t, g t * coeff (z t) u h p) :
    (d:ℝ)^(5*q) * ‖∑ t, g t‖^2 ≤ Fintype.card τ * (growth v)^2 := by
  have ht := label_observed (probe q hb) _ _ _ (sees hb z hz u hu g v he) ()
  have hc : (Fintype.card (W q d) : ℝ) = (d:ℝ)^q := by simp [W]
  rw [Fintype.card_prod,Nat.cast_mul,hc,one_pow,mul_one] at ht
  have ho : observed (mix d z g) (fun (_ : Unit) (_ : W q d) => univ) () = ‖mix d z g‖^2 :=
    (GrowthAlignment.rowSquare _).symm
  rw [ho] at ht
  have hd : 0 < (d:ℝ)^q := pow_pos (by exact_mod_cast NeZero.pos d) _
  apply le_of_mul_le_mul_left _ hd
  calc
    _ = ((d:ℝ)^q)^2 * ((d:ℝ)^q * (d:ℝ)^q) * ((d:ℝ)^q * ‖∑ t, g t‖)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mix_lower z hz g) (by positivity)
    _ = Fintype.card τ * (((d:ℝ)^q)^2 * ((d:ℝ)^q * (d:ℝ)^q) * ‖mix d z g‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

/-- Batches can recompile complex linear combinations of at most card τ
copies at any one unit-phase interpolation point per batch. The output
terms themselves have unrestricted rank budget. -/
theorem openai [NeZero d] (hb : 8*d ≤ b) (z : β → τ → Fin q → ℂ)
    (hz : ∀ i t l, ‖z i t l‖ = 1) (u : β → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (g : β → τ → ℂ) (hm : ∑ i, ∑ t, g i t = 1) (v : β → ρ → Output q b)
    (hv : ∀ i h p, entry (v i) h p = ∑ t, g i t * coeff (z i t) (u i) h p) :
    (d:ℝ)^(5*q) ≤ Fintype.card τ * (∑ i, growth (v i))^2 := by
  have hs : (1:ℝ) ≤ ∑ i, ‖∑ t, g i t‖ := by
    simpa [hm] using norm_sum_le univ (fun i => ∑ t, g i t)
  have he := sum_squared (a := (d:ℝ)^(5*q)) (b := Fintype.card τ) (by positivity) (by positivity)
    (fun i => ‖∑ t, g i t‖) (fun i => growth (v i)) (fun _ => growth_nn _)
    (fun i => one hb _ (hz i) _ (hu i) _ _ (hv i))
  simpa only [one_pow,mul_one] using (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ zero_le_one hs 2) (show 0 ≤ (d:ℝ)^(5*q) by positivity)).trans he
#print axioms openai
end
end GrowthRoute.Direct
