import GrowthJointRect

/-! Ordinary and signed correlation bounds hold for the same measure
as the two paired subspace bounds. -/
namespace GrowthJoint
open Matrix GrowthAlignment GrowthSpread GrowthChord Finset GrowthExact GrowthSpreadNext
  GrowthFraction GrowthLens GrowthSigned
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {τ : Type} [Fintype τ]

variable {𝕜 : Type} [RCLike 𝕜] {ι σ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype σ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "D" => Double ι
local notation "T" => target ι 𝕜
variable (B C : τ → Matrix ι ι 𝕜) (F G : σ → Matrix ι ι 𝕜)
local notation "Y" => frame B C (fun _ => 1)
local notation "Z" => frame F G (fun _ => 1)
variable (A : τ → Matrix ι ι 𝕜) (E : σ → Matrix ι ι 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "h" => (fun s => growth (E s) (F s) (G s))
local notation "Cap" => (fun p : τ × σ => g (Prod.fst p) * h (Prod.snd p) * corr A E (Prod.fst p) (Prod.snd p))

def gain (p : τ × σ) := price B C F G A E p / (g p.1 * h p.2)

omit [Fintype τ] [Fintype σ] in
theorem gain_bounds (p : τ × σ) : 0 ≤ gain B C F G A E p ∧
    gain B C F G A E p ≤ corr A E p.1 p.2 ∧
    g p.1 * h p.2 * gain B C F G A E p = price B C F G A E p := by
  obtain ⟨hl,hu⟩ := price_bounds B C F G A E p
  change price B C F G A E p ≤ g p.1 * h p.2 * corr A E p.1 p.2 at hu
  have hn : 0 ≤ g p.1 * h p.2 := by unfold growth; positivity
  refine ⟨div_nonneg hl hn,?_⟩
  rcases hn.eq_or_lt with hz | hp
  · rw [← hz,zero_mul] at hu
    have he := le_antisymm hu hl
    simp only [gain,he,zero_div,mul_zero]
    exact ⟨norm_nonneg _,trivial⟩
  unfold gain
  exact ⟨(div_le_iff₀ hp).mpr (hu.trans_eq (mul_comm _ _)),mul_div_cancel₀ _ hp.ne'⟩

open Real
theorem certificate (ha : ∑ t, term (A t) (B t) (C t) = 1)
    (he : ∑ s, term (E s) (F s) (G s) = 1) (hn : 0 < n) :
    ∃ p : τ × σ → ℝ, Law (vectors B G) (price B C F G A E) p ∧
      Law (right C F) (price B C F G A E) p ∧
      (∀ S : Finset (τ × σ), n^4 * ∑ i ∈ S, p i ≤ min (leftSize B G S) (rightSize C F S)) ∧
      4*log n ≤ entropy p ∧
      4*log n ≤ entropy p + ∑ i, p i * log (price B C F G A E i) ∧
      4*log n ≤ entropy p + ∑ i, p i * log (Cap i) ∧
      4*log n - log ((∑ t, g t)*(∑ s, h s)) ≤ ∑ i, p i * log (gain B C F G A E i) ∧
      4*log n - log ((∑ t, g t)*(∑ s, h s)) ≤ ∑ i, p i * log (corr A E i.1 i.2) := by
  obtain ⟨p,hp,hq⟩ := exact_law B C F G A E ha he hn
  have hd : (Fintype.card D:ℝ) = n^4 := by
    simp only [Double,Fintype.card_prod,Nat.cast_mul]
    ring
  have hg (i : τ × σ) : 0 ≤ g i.1 * h i.2 := by unfold growth; positivity
  have hw : (∑ i : τ × σ, g i.1*h i.2) = (∑ t, g t)*(∑ s, h s) := by
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hu := GrowthSigned.relax (vectors B G) hp (fun i => (price_bounds B C F G A E i).2)
  have ho := logs (a:=(Fintype.card D:ℝ)) (p:=p) («g»:=fun i => g i.1*h i.2)
    (c:=fun i => corr A E i.1 i.2) (by rw [hd]; positivity) hp.1 hg hu.2.1
  have hs := logs (a:=(Fintype.card D:ℝ)) (p:=p) («g»:=fun i => g i.1*h i.2)
    (c:=gain B C F G A E) (by rw [hd]; positivity) hp.1 hg
    (by intro i; rw [(gain_bounds B C F G A E i).2.2]; exact hp.2.1 i)
  have heq (i) := (gain_bounds B C F G A E i).2.2
  simp only [hd,log_pow,show ((4:ℕ):ℝ) = 4 by norm_num,hw,heq] at ho hs
  exact ⟨p,hp,hq,subspaces B C F G hp hq,ho.1,hs.2.1,ho.2.1,hs.2.2,ho.2.2⟩

#print axioms gain_bounds
#print axioms certificate
end
end GrowthJoint
