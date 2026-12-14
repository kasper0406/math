import GrowthFractionEntropy

namespace GrowthFraction
open Finset Matrix Module
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {τ : Type} [Fintype τ] [DecidableEq τ]
open GrowthLens Matrix GrowthAlignment GrowthSpread GrowthChord Finset GrowthExact GrowthSpreadNext
open scoped Matrix.Norms.Frobenius


variable {𝕜 : Type} [RCLike 𝕜] {ι σ : Type}
  [Fintype ι] [DecidableEq ι]  [Fintype σ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "D" => Double ι
local notation "U" => Matrix (Double ι) (Double ι) 𝕜
local notation "T" => target ι 𝕜
variable (B C : τ → Matrix ι ι 𝕜) (F G : σ → Matrix ι ι 𝕜)
local notation "Y" => frame B C (fun _ => 1)
local notation "Z" => frame F G (fun _ => 1)

variable (A : τ → Matrix ι ι 𝕜) (E : σ → Matrix ι ι 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "h" => (fun s => growth (E s) (F s) (G s))


local notation "Cap" => (fun p : τ × σ => g (Prod.fst p) * h (Prod.snd p) * corr A E (Prod.fst p) (Prod.snd p))

def vectors (p : τ × σ) (i : D) : 𝕜 := pair B G p.1 p.2 i ()

omit [DecidableEq τ] in
theorem exact_law (ha : ∑ t, term (A t) (B t) (C t) = 1)
    (he : ∑ s, term (E s) (F s) (G s) = 1) (hn : 0 < n) :
    ∃ p : τ × σ → ℝ, Law (vectors B G) Cap p := by
  classical
  have hw : Y * rows A g = T := exact_frame A B C (fun _ => 1) g ha (fun _ => one_mul _)
  have hv : Z * rows E h = T := exact_frame E F G (fun _ => 1) h he (fun _ => one_mul _)
  let H := rows A g * (rows E h)ᴴ
  have hh : Y * H * Zᴴ = T*Tᴴ := by
    unfold H
    rw [← Matrix.mul_assoc,Matrix.mul_assoc,← conjTranspose_mul,hw,hv]
  have hu := GrowthLens.expand B C F G H
  rw [hh,turn_target] at hu
  refine law (vectors B G) Cap _ _ hu.symm ?_ ?_ ?_
  · intro p
    exact (GrowthLens.size B C F G p.1 p.2 _).trans_eq (entry B C F G A E _ _)
  · intro P t ht
    have hz : P * pair B G t.1 t.2 = 0 := by
      ext i j : 1
      cases j
      exact congrFun ht i
    rw [Matrix.mul_smul,hz,smul_zero]
  · simp only [Double,Fintype.card_prod,Nat.cast_mul]
    positivity

open Real
omit [DecidableEq τ] in
theorem certificate (ha : ∑ t, term (A t) (B t) (C t) = 1)
    (he : ∑ s, term (E s) (F s) (G s) = 1) (hn : 0 < n) :
    ∃ p : τ × σ → ℝ, Law (vectors B G) Cap p ∧
      4*log n ≤ entropy p ∧ 4*log n ≤ entropy p + ∑ i, p i * log (Cap i) ∧
      4*log n - log ((∑ t, g t)*(∑ s, h s)) ≤ ∑ i, p i * log (corr A E i.1 i.2) := by
  obtain ⟨p,hp⟩ := exact_law B C F G A E ha he hn
  have hd : (Fintype.card D:ℝ) = n^4 := by
    simp only [Double,Fintype.card_prod,Nat.cast_mul]
    ring
  have hu := logs (a:=(Fintype.card D:ℝ)) (p:=p) («g»:=fun i => g i.1*h i.2)
    (c:=fun i => corr A E i.1 i.2) (by rw [hd]; positivity) hp.1
    (fun i => by unfold growth; positivity) hp.2.1
  rw [hd,log_pow,show ((4:ℕ):ℝ) = 4 by norm_num] at hu
  have hw : (∑ i : τ × σ, g i.1*h i.2) = (∑ t, g t)*(∑ s, h s) := by
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    simp only [Finset.mul_sum]
  exact ⟨p,hp,by simpa only [hw] using hu⟩

#print axioms exact_law
#print axioms certificate

end
end GrowthFraction
