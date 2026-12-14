import GrowthSharedUniversal

/-! A rank obstruction to attaining optimal growth by recomposition.
If an off-label coordinate of the first map sees every copy, each
input label needs at least L+m terms for exact optimal output cost. -/
namespace GrowthShared
open Matrix Finset GrowthGadget
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 σ ι τ ρ : Type*} [RCLike 𝕜]
  [Fintype σ] [Fintype ι] [Fintype τ] [Fintype ρ]
  [DecidableEq σ] [DecidableEq ι] [DecidableEq τ]

/-- Capped matched contribution of an output term. -/
def matchedPart (h : σ) (u : Atom 𝕜 σ (σ × ι) (σ × ι)) : ℝ :=
  min 1 (‖u.x () h‖ * (‖retain h u.y‖ * ‖retain h u.z‖))

omit [DecidableEq σ] [DecidableEq ι] in
theorem part_bound (h : σ) (u : Atom 𝕜 σ (σ × ι) (σ × ι)) :
    matchedPart h u ≤ ‖u.x () h‖ * (‖u.y‖ * ‖u.z‖) :=
  (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (retain_le h u.y) (retain_le h u.z) (norm_nonneg _) (norm_nonneg _))
    (norm_nonneg _))

omit [DecidableEq σ] in
theorem pair_coords (x : Row 𝕜 σ) {h k : σ} (hk : h ≠ k) :
    ‖x () h‖^2 + ‖x () k‖^2 ≤ ‖x‖^2 := by
  classical
  rw [GrowthAlignment.rowSquare,Fintype.sum_unique]
  have hw := sum_le_univ_sum_of_nonneg (s := {h,k}) (f := fun i => ‖x () i‖^2)
    (fun i => sq_nonneg _)
  simpa [hk] using hw

omit [DecidableEq σ] [DecidableEq ι] in
theorem part_rigid {h k : σ} (hk : h ≠ k) (u : Atom 𝕜 σ (σ × ι) (σ × ι)) :
    matchedPart h u ≤ mass u ∧
    (matchedPart h u = mass u → u.x () k ≠ 0 → matchedPart h u = 0) := by
  have hc := pair_coords u.x hk
  have hh : ‖u.x () h‖ ≤ ‖u.x‖ :=
    le_of_sq_le_sq (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hc) (norm_nonneg _)
  have he := part_bound h u
  refine ⟨he.trans (mul_le_mul_of_nonneg_right hh (by positivity)), ?_⟩
  intro eq hn
  have hlt : ‖u.x () h‖ < ‖u.x‖ := by
    nlinarith [norm_pos_iff.mpr hn, norm_nonneg u.x]
  rw [eq]
  unfold mass
  by_cases hz : ‖u.y‖ * ‖u.z‖ = 0
  · rw [hz,mul_zero]
  · have hp := lt_of_le_of_ne (show 0 ≤ ‖u.y‖ * ‖u.z‖ from by positivity) (Ne.symm hz)
    exact False.elim ((mul_lt_mul_of_pos_right hlt hp).not_ge (eq.symm.trans_le he))

theorem matched_lower (h : σ) (v : ρ → Atom 𝕜 σ (σ × ι) (σ × ι))
    (he : value v = value (target (fun k => if k = h then (1:𝕜) else 0))) :
    (Fintype.card ι : ℝ) ≤ ∑ t, matchedPart h (v t) := by
  let y := fun t => Matrix.of (fun _ : Unit => fun i : ι => star ((v t).y () (h,i)))
  have he' : ∑ t, (v t).x () h • ((y t)ᴴ * retain h (v t).z) = 1 := by
    ext i j
    have hu := congrArg (fun M => M ((),(),()) (h,(h,i),(h,j))) he
    simpa [value_apply, Matrix.sum_apply,Matrix.smul_apply,Matrix.mul_apply,y,retain,
      Matrix.one_apply, target, basis, mul_ite,ite_mul,eq_comm (a := j)] using hu
  have hy (t) : ‖y t‖ = ‖retain h (v t).y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [GrowthAlignment.rowSquare,y,retain]
  simpa only [hy,matchedPart] using
    clipped (fun t => (v t).x () h) y (fun t => retain h (v t).z) he'

variable (F : Matrix τ σ 𝕜) (G H : Matrix (τ × σ) (σ × ι) 𝕜)
  (u : ρ → Atom 𝕜 τ (τ × σ) (τ × σ))

theorem input_slice (h k : σ)
    (hu : value u = value (source (fun g => if g = h then (1:𝕜) else 0)))
    (i j : τ) :
    (∑ t, ((u t).x * F) () k * ((u t).y () (i,h) * (u t).z () (j,h))) =
      if i = j then F i k else 0 := by
  have hs : value (push F (1 : Matrix (τ × σ) (τ × σ) 𝕜) (1 : Matrix (τ × σ) (τ × σ) 𝕜) ∘ u) = value
      (push F (1 : Matrix (τ × σ) (τ × σ) 𝕜) (1 : Matrix (τ × σ) (τ × σ) 𝕜) ∘ source (τ := τ) (fun g => if g = h then (1:𝕜) else 0)) := by
    rw [value_push,value_push,hu]
  have hw := congrArg (fun M => M ((),(),()) (k,(i,h),(j,h))) hs
  by_cases hij : i = j
  · subst j
    simpa [value_apply,push,source,basis,ite_mul,mul_ite,Matrix.mul_apply] using hw
  · simpa [value_apply,push,source,basis,ite_mul,mul_ite,Matrix.mul_apply,hij,Ne.symm hij] using hw

/-- Two clipped identities on disjoint terms. Slice by the off-label
coordinate before applying the other maps, and by the own label after
applying them. The expense of attaining the exact minimum is rank. -/
theorem rank_label (h k : σ) (hk : h ≠ k) (hf : ∀ i, F i k ≠ 0)
    (hu : value u = value (source (fun g => if g = h then (1:𝕜) else 0)))
    (hv : value (push F G H ∘ u) = value (target (fun g => if g = h then (1:𝕜) else 0)))
    (hc : growth (push F G H ∘ u) ≤ Fintype.card ι)
    (b : ρ → ℝ) (hb : ∀ t, 0 ≤ b t)
    (hcost : ∀ t, (u t).x ≠ 0 → 1 ≤ b t) :
    (Fintype.card τ : ℝ) + Fintype.card ι ≤ ∑ t, b t := by
  let v := push F G H ∘ u
  let y := fun t => Matrix.of (fun _ : Unit => fun i : τ =>
    star ((u t).y () (i,h) / F i k))
  let z := fun t => Matrix.of (fun _ : Unit => fun j : τ => (u t).z () (j,h))
  have he : ∑ t, (v t).x () k • ((y t)ᴴ * z t) = 1 := by
    ext i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.mul_apply,y,z,
      conjTranspose_apply,Matrix.of_apply,star_star,Fintype.sum_unique,smul_eq_mul,
      Matrix.one_apply,div_mul_eq_mul_div,← mul_div_assoc,← sum_div]
    change (∑ t, ((u t).x * F) () k * ((u t).y () (i,h) * (u t).z () (j,h))) /
      F i k = _
    rw [input_slice F u h k hu]
    split <;> simp [hf i]
  have hs := matched_lower h v hv
  have hle (t) := (part_rigid hk (v t)).1
  have heq : ∀ t ∈ univ, matchedPart h (v t) = mass (v t) :=
    (sum_eq_sum_iff_of_le (fun t _ => hle t)).mp
      (le_antisymm (sum_le_sum (fun t _ => hle t)) (hc.trans hs))
  apply (add_le_add (clipped (fun t => (v t).x () k) y z he) hs).trans
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  by_cases hx : (u t).x = 0
  · have hx' : (v t).x = 0 := by simp [v,push,hx]
    simpa [matchedPart,hx'] using hb t
  apply le_trans _ (hcost t hx)
  by_cases h0 : (v t).x () k = 0
  · simp [h0,matchedPart]
  · rw [(part_rigid hk (v t)).2 (heq t ht) h0,add_zero]
    exact min_le_left _ _

/-- If every label has a complementary coordinate seen by all first
images, attaining the optimal cost on the single-label inputs forces
at least s(L+m) terms in any plan carrying one label per term. -/
theorem rank_plan (x : τ → Row 𝕜 σ) (Y Z : τ → σ → Row 𝕜 (σ × ι))
    (hfull : Full x Y Z)
    (hx : ∀ h : σ, ∃ k : σ, h ≠ k ∧ ∀ r, x r () k ≠ 0)
    (tag : ρ → σ)
    (hu : ∀ a : σ → 𝕜, value (fun t => weight (a (tag t)) (u t)) =
      value (source a))
    (hc : ∀ h : σ, growth (push (firstMap x) (otherMap Y) (otherMap Z) ∘
      (fun t => weight (if tag t = h then (1:𝕜) else 0) (u t))) ≤ Fintype.card ι) :
    Fintype.card σ * (Fintype.card τ + Fintype.card ι) ≤ Fintype.card ρ := by
  have hh (h : σ) : (Fintype.card τ : ℝ) + Fintype.card ι ≤
      ∑ t, if tag t = h then (1:ℝ) else 0 := by
    obtain ⟨k,hk,hf⟩ := hx h
    let a (j : σ) := if j = h then (1:𝕜) else 0
    refine rank_label (firstMap x) (otherMap Y) (otherMap Z)
      (fun t => weight (a (tag t)) (u t)) h k hk hf (hu a) ?_ (hc h) _
      (fun t => by split <;> norm_num) ?_
    · rw [value_push,hu,← value_push]
      exact realizes x Y Z hfull a
    · intro t hne
      by_cases ht : tag t = h
      · simp [ht]
      · simp [weight,a,ht] at hne
  have hs := sum_le_sum (s := univ) (fun h _ => hh h)
  rw [sum_comm (s := univ) (t := univ) (f := fun h t => if tag t = h then (1:ℝ) else 0)] at hs
  simp at hs
  rw [mul_add]
  exact_mod_cast hs

#print axioms matched_lower
#print axioms rank_label
#print axioms rank_plan
end
end GrowthShared
