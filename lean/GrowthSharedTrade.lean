import GrowthSharedNorm

/-!
A quantitative obstruction to simultaneously minimizing growth on
both sides of a restriction. No bound on the number of terms.
-/
namespace GrowthShared
open Matrix Finset GrowthGadget
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 I J K A B C τ ρ : Type*} [RCLike 𝕜]
  [Fintype I] [Fintype J] [Fintype K] [Fintype A] [Fintype B] [Fintype C]
  [Fintype τ] [Fintype ρ] [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- Smoothly interpolate from an exact minimum on the source side.
This form avoids any convention for cube roots. -/
theorem sum_trade (a c : ℝ) (hc : 0 ≤ c) (D w v : ρ → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hv : ∀ t, 0 ≤ v t) (hD : ∀ t, D t ≤ w t)
    (ht : ∀ t, max 0 (a * D t - Real.sqrt (2 * w t * (w t - D t))) ^ 3 ≤
      c * w t ^ 2 * v t) :
    max 0 (a * (∑ t, D t) - Real.sqrt (2 * (∑ t, w t) * ((∑ t, w t) - ∑ t, D t))) ^ 3 ≤
      c * (∑ t, w t)^2 * (∑ t, v t) := by
  let e (t : ρ) := Real.sqrt (2 * w t * (w t - D t))
  let r (t : ρ) := max 0 (a * D t - e t)
  have hr t : 0 ≤ r t := le_max_left _ _
  have hs : ∑ t, e t ≤ Real.sqrt (2 * (∑ t, w t) * ((∑ t, w t) - ∑ t, D t)) := by
    apply Real.le_sqrt_of_sq_le
    rw [Finset.mul_sum,← sum_sub_distrib]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun t _ => mul_nonneg (by norm_num) (hw t))
      (fun t _ => sub_nonneg.mpr (hD t))
    intro t _
    exact (Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) (hw t))
      (sub_nonneg.mpr (hD t)))).le
  have hr' := sum_nonneg (s := univ) (fun t _ => hr t)
  have he : a * (∑ t, D t) - Real.sqrt (2 * (∑ t, w t) * ((∑ t, w t) - ∑ t, D t)) ≤
      ∑ t, r t := by
    apply (sub_le_sub_left hs _).trans
    rw [Finset.mul_sum,← sum_sub_distrib]
    exact sum_le_sum fun t _ => le_max_right _ _
  apply (pow_le_pow_left₀ (le_max_left _ _) (max_le hr' he) 3).trans
  let b t := Real.sqrt (c * r t * v t)
  have hb (t) : 0 ≤ b t := Real.sqrt_nonneg _
  have hb2 (t) : (b t)^2 = c * r t * v t :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg hc (hr t)) (hv t))
  have hs₁ : (∑ t, r t)^2 ≤ (∑ t, w t) * ∑ t, b t := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun t _ => hw t) (fun t _ => hb t)
    intro t _
    apply le_of_sq_le_sq _ (mul_nonneg (hw t) (hb t))
    rw [mul_pow, hb2]
    calc
      _ = r t ^ 3 * r t := by ring
      _ ≤ (c * w t ^ 2 * v t) * r t := mul_le_mul_of_nonneg_right (ht t) (hr t)
      _ = _ := by ring
  have hs₂ : (∑ t, b t)^2 ≤ (c * ∑ t, r t) * ∑ t, v t := by
    rw [Finset.mul_sum univ r c]
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun t _ => mul_nonneg hc (hr t))
      (fun t _ => hv t) (fun t _ => (hb2 t).le)
  rcases hr'.eq_or_lt with h|h
  · have hh := sum_nonneg (s := univ) (fun t _ => hv t)
    rw [← h,zero_pow (by decide : 3 ≠ 0)]
    positivity
  apply le_of_mul_le_mul_left _ h
  calc
    _ = ((∑ t, r t)^2)^2 := by ring
    _ ≤ ((∑ t, w t) * ∑ t, b t)^2 := pow_le_pow_left₀ (sq_nonneg _) hs₁ 2
    _ = _ := mul_pow _ _ 2
    _ ≤ _ := mul_le_mul_of_nonneg_left hs₂ (sq_nonneg (∑ t, w t))
    _ = _ := by ring

/-- After rescaling, the map is contractive but never maps an input
basis vector to a vector shorter than a. -/
structure Leverage (F : Matrix I A 𝕜) (a d : ℝ) : Prop where
  scale : 0 ≤ d
  contract : ∀ x : Row 𝕜 I, d * ‖x * F‖ ≤ ‖x‖
  floor : ∀ i : I, a ≤ d * ‖basis (𝕜 := 𝕜) i * F‖

omit [DecidableEq I] in
theorem row_sq (x : Row 𝕜 I) : ‖x‖^2 = ∑ i, ‖x () i‖^2 := by
  rw [GrowthAlignment.rowSquare,Fintype.sum_unique]

theorem drop_row (x : Row 𝕜 I) (i : I) :
    ‖x - x () i • basis i‖^2 + ‖x () i‖^2 = ‖x‖^2 := by
  rw [row_sq,row_sq,← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ (fun j => ‖x () j‖^2) (mem_univ i)]
  have he : (∑ j ∈ univ.erase i, ‖(x - x () i • basis i : Row 𝕜 I) () j‖^2) =
      ∑ j ∈ univ.erase i, ‖x () j‖^2 := by
    apply sum_congr rfl
    intro j hj
    simp [basis,Ne.symm (mem_erase.mp hj).1]
  rw [he]
  simp [basis,add_comm]

theorem Leverage.coord {F : Matrix I A 𝕜} {a d b D : ℝ} (hf : Leverage F a d)
    (ha : 0 ≤ a) (x : Row 𝕜 I) (hb : 0 ≤ b) (i : I) (hd : D ≤ ‖x () i‖ * b) :
    D ≤ ‖x‖ * b ∧ max 0 (a * D - Real.sqrt (2 * (‖x‖ * b) * (‖x‖ * b - D))) ≤
      d * ‖x * F‖ * b := by
  let l := x () i • basis (𝕜 := 𝕜) i
  have hr : ‖x-l‖^2 + ‖x () i‖^2 = ‖x‖^2 := drop_row x i
  have hx : ‖x () i‖ ≤ ‖x‖ :=
    le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans hr.le) (norm_nonneg _)
  have he : D ≤ ‖x‖ * b := hd.trans (mul_le_mul_of_nonneg_right hx hb)
  have hs : ‖x-l‖ * b ≤ Real.sqrt (2 * (‖x‖ * b) * (‖x‖ * b - D)) := by
    apply Real.le_sqrt_of_sq_le
    calc
      _ = ((‖x‖ * b)^2 - (‖x () i‖ * b)^2) := by
        rw [mul_pow,eq_sub_of_add_eq hr,mul_pow,mul_pow]
        ring
      _ ≤ 2 * (‖x‖ * b) * (‖x‖ * b - ‖x () i‖ * b) := by
        nlinarith [sq_nonneg (‖x‖ * b - ‖x () i‖ * b)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left hd _) (by positivity)
  have hd0 := hf.scale
  have hl : a * ‖x () i‖ ≤ d * ‖x * F‖ + ‖x-l‖ := by
    calc
      _ ≤ (d * ‖basis (𝕜 := 𝕜) i * F‖) * ‖x () i‖ :=
        mul_le_mul_of_nonneg_right (hf.floor i) (norm_nonneg _)
      _ = d * ‖l * F‖ := by rw [show l = _ from rfl,Matrix.smul_mul,norm_smul]; ring
      _ = d * ‖x * F - (x-l) * F‖ := by rw [Matrix.sub_mul,sub_sub_cancel]
      _ ≤ d * (‖x * F‖ + ‖(x-l) * F‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hd0
      _ ≤ _ := by rw [mul_add]; exact add_le_add_right (hf.contract (x-l)) _
  refine ⟨he,max_le (by positivity) (sub_le_iff_le_add.mpr ?_)⟩
  apply (mul_le_mul_of_nonneg_left hd ha).trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hl hb).trans
  rw [add_mul]
  exact add_le_add_right hs _

omit [DecidableEq I] in
theorem subcoords (x : Row 𝕜 I) (i : τ → I) (hi : Function.Injective i) :
    ∑ r, ‖x () (i r)‖^2 ≤ ‖x‖^2 := by
  classical
  rw [row_sq,← sum_image (f := fun a => ‖x () a‖^2) hi.injOn]
  exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] [Fintype I] in
theorem peak [Nonempty τ] (x : Row 𝕜 I) (y : Row 𝕜 J) (z : Row 𝕜 K)
    (i : τ → I) (j : τ → J) (k : τ → K) (hj : Function.Injective j) (hk : Function.Injective k) :
    ∃ p, (∑ r, RCLike.re (x () (i r) * (y () (j r) * z () (k r)))) ≤
      ‖x () p‖ * (‖y‖ * ‖z‖) := by
  obtain ⟨r,_,hmax⟩ := exists_max_image univ (fun t => ‖x () (i t)‖) univ_nonempty
  refine ⟨i r,?_⟩
  have hc : ∑ t, ‖y () (j t)‖ * ‖z () (k t)‖ ≤ ‖y‖ * ‖z‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    apply (sum_mul_sq_le_sq_mul_sq univ (fun t => ‖y () (j t)‖) (fun t => ‖z () (k t)‖)).trans
    exact mul_le_mul (subcoords y j hj) (subcoords z k hk)
      (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro t ht
  apply (RCLike.re_le_norm _).trans
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (hmax t ht) (by positivity)

variable {F : Matrix I A 𝕜} {G : Matrix J B 𝕜} {H : Matrix K C 𝕜}
  {a d e f : ℝ}

/-- Pairing with an orthogonal diagonal gives a common test on all three legs. -/
theorem atom_trade [Nonempty τ] (hf : Leverage F a d) (hg : Leverage G a e)
    (hh : Leverage H a f) (ha : 0 ≤ a)
    (i : τ → I) (j : τ → J) (k : τ → K)
    (hi : Function.Injective i) (hj : Function.Injective j) (hk : Function.Injective k)
    (u : Atom 𝕜 I J K) :
    let D := ∑ r, RCLike.re (u.x () (i r) * (u.y () (j r) * u.z () (k r)))
    D ≤ mass u ∧ max 0 (a * D - Real.sqrt (2 * mass u * (mass u - D))) ^ 3 ≤
      d * e * f * mass u ^ 2 * mass (push F G H u) := by
  intro D
  obtain ⟨p,hp⟩ := peak u.x u.y u.z i j k hj hk
  obtain ⟨q,hq⟩ := peak u.y u.x u.z j i k hi hk
  obtain ⟨r,hr⟩ := peak u.z u.x u.y k i j hi hj
  have hq' : D ≤ ‖u.y () q‖ * (‖u.x‖ * ‖u.z‖) := by
    simpa only [D,mul_left_comm,mul_comm,mul_assoc] using hq
  have hr' : D ≤ ‖u.z () r‖ * (‖u.x‖ * ‖u.y‖) := by
    simpa only [D,mul_left_comm,mul_comm,mul_assoc] using hr
  obtain ⟨hw,h₁⟩ := hf.coord ha u.x (by positivity) p hp
  have h₂ := (hg.coord ha u.y (by positivity) q hq').2
  have h₃ := (hh.coord ha u.z (by positivity) r hr').2
  rw [mul_left_comm ‖u.y‖ ‖u.x‖] at h₂
  rw [mul_left_comm ‖u.z‖ ‖u.x‖,mul_comm ‖u.z‖ ‖u.y‖] at h₃
  refine ⟨hw,?_⟩
  have hd0 := hf.scale
  have he0 := hg.scale
  rw [pow_succ,sq]
  apply (mul_le_mul (mul_le_mul h₁ h₂ (le_max_left _ _) (by positivity)) h₃
    (le_max_left _ _) (by positivity)).trans
  simp only [mass,push]
  exact le_of_eq (by ring)

/-- The diagonal tested can depend on the term, provided the sum of
the pairings is controlled. -/
theorem diagonal_trade [Nonempty τ] (hf : Leverage F a d) (hg : Leverage G a e)
    (hh : Leverage H a f) (ha : 0 ≤ a)
    (i : ρ → τ → I) (j : ρ → τ → J) (k : ρ → τ → K)
    (hi : ∀ t, Function.Injective (i t)) (hj : ∀ t, Function.Injective (j t))
    (hk : ∀ t, Function.Injective (k t))
    (u : ρ → Atom 𝕜 I J K) (N : ℝ)
    (he : (∑ t, ∑ r, RCLike.re ((u t).x () (i t r) * ((u t).y () (j t r) *
      (u t).z () (k t r)))) = N) :
    N ≤ growth u ∧
    max 0 (a * N - Real.sqrt (2 * growth u * (growth u - N))) ^ 3 ≤
      d * e * f * growth u ^ 2 * growth (push F G H ∘ u) := by
  rw [← he]
  have hw (t) := atom_trade hf hg hh ha (i t) (j t) (k t) (hi t) (hj t) (hk t) (u t)
  exact ⟨sum_le_sum (fun t _ => (hw t).1),sum_trade a (d*e*f)
    (mul_nonneg (mul_nonneg hf.scale hg.scale) hh.scale) _
    (fun t => mass (u t)) (fun t => mass (push F G H (u t)))
    (fun t => by unfold mass; positivity) (fun t => by unfold mass; positivity)
    (fun t => (hw t).1) (fun t => (hw t).2)⟩

/-- A scaled orthogonal-column map has the needed leverage as soon
as its individual scaled rows have the stated lower bound. -/
theorem of_gram [DecidableEq A] (hd : 0 ≤ d)
    (hx : ((d^2:ℝ) : 𝕜) • (Fᴴ * F) = 1)
    (hl : ∀ i, a ≤ d * ‖basis (𝕜 := 𝕜) i * F‖) : Leverage F a d := by
  obtain ⟨U,hu,h⟩ := adjoint_section hx
  refine ⟨hd,?_,hl⟩
  intro x
  rw [← lift_length hd h (x * F)]
  exact (hu.contraction x).1

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq τ]

/-- Every single-label-weighted decomposition of all the scalar sources.
No separation equation or rank hypothesis is required. Both growth
quantities are for the all-ones input. -/
theorem robust [Nonempty τ] {X : Matrix τ σ 𝕜}
    {Y Z : Matrix (τ × σ) (σ × ι) 𝕜} (hx : Leverage X a d)
    (hy : Leverage Y a e) (hz : Leverage Z a f) (ha : 0 ≤ a)
    (u : ρ → Atom 𝕜 τ (τ × σ) (τ × σ)) (tag : ρ → σ)
    (hu : ∀ b : σ → 𝕜, value (fun t => weight (b (tag t)) (u t)) =
      value (source b)) :
    let N := (Fintype.card τ : ℝ) * Fintype.card σ
    N ≤ growth u ∧
    max 0 (a * N - Real.sqrt (2 * growth u * (growth u - N))) ^ 3 ≤
      d * e * f * growth u ^ 2 * growth (push X Y Z ∘ u) := by
  let j (t : ρ) (r : τ) := (r,tag t)
  have hj (t) : Function.Injective (j t) := fun _ _ he => (Prod.mk.inj he).1
  refine diagonal_trade hx hy hz ha (fun _ => id) j j (fun _ => Function.injective_id)
    hj hj u _ ?_
  have hcoef (r : τ) (h : σ) :
      ∑ t, (if tag t = h then (1:𝕜) else 0) *
        ((u t).x () r * ((u t).y () (r,h) * (u t).z () (r,h))) = 1 := by
    have hh := congrArg (fun M => M ((),(),()) (r,(r,h),(r,h)))
      (hu (fun k => if k = h then 1 else 0))
    simp only [value_apply,weight,Matrix.smul_apply,smul_eq_mul] at hh
    simpa [source,basis,mul_assoc,ite_mul,mul_ite] using hh
  rw [sum_comm]
  have hsum (r : τ) :
      (∑ t, RCLike.re ((u t).x () (id r) * ((u t).y () (j t r) * (u t).z () (j t r)))) =
        (Fintype.card σ : ℝ) := by
    have hh := congrArg RCLike.re (sum_congr (s₁ := univ) (s₂ := univ) rfl
      (fun h _ => hcoef r h))
    rw [sum_comm] at hh
    simpa [j,ite_mul] using hh
  simp_rw [hsum]
  simp

#print axioms diagonal_trade
#print axioms of_gram
#print axioms robust
end
end GrowthShared
