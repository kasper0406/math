import GrowthSharedTrade

/-! No tag or universality hypothesis on the source decomposition.
A uniform lower singular value on each copy sector suffices. -/
namespace GrowthShared
open Matrix Finset GrowthGadget
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 σ τ ρ A B C : Type*} [RCLike 𝕜]
  [Fintype σ] [Fintype τ] [Fintype ρ] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq τ]

/-- Keep the rows of one copy in the original coordinates. -/
def sector (x : Row 𝕜 (τ × σ)) (r : τ) : Row 𝕜 (τ × σ) :=
  Matrix.of fun _ i => if r = i.1 then x () i else 0

def blocks (x : Row 𝕜 (τ × σ)) : Row ℝ τ :=
  Matrix.of fun _ r => ‖retain r x‖

omit [DecidableEq τ] in
theorem blocks_norm (x : Row 𝕜 (τ × σ)) : ‖blocks x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [row_sq,blocks,Fintype.sum_prod_type,retain]

theorem sector_drop (x : Row 𝕜 (τ × σ)) (r : τ) :
    ‖x - sector x r‖^2 + ‖retain r x‖^2 = ‖x‖^2 := by
  have he : ‖x - sector x r‖^2 =
      ‖blocks x - blocks x () r • basis (𝕜 := ℝ) r‖^2 := by
    rw [row_sq,row_sq,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro k _
    by_cases hr : r = k
    · subst k
      simp [sector,basis]
    · simp [sector,basis,hr,blocks,row_sq,retain]
  rw [he,← blocks_norm x]
  simpa [blocks] using drop_row (blocks x) r

/-- A scaled contraction preserving a specified fraction of every
vector supported in one copy. -/
structure SectorFloor (G : Matrix (τ × σ) B 𝕜) (a e : ℝ) : Prop where
  scale : 0 ≤ e
  contract : ∀ x : Row 𝕜 (τ × σ), e * ‖x * G‖ ≤ ‖x‖
  floor : ∀ (x : Row 𝕜 (τ × σ)) (r : τ), a * ‖retain r x‖ ≤ e * ‖sector x r * G‖

variable {F : Matrix τ A 𝕜} {G : Matrix (τ × σ) B 𝕜} {H : Matrix (τ × σ) C 𝕜}
  {a d e f : ℝ}

theorem SectorFloor.coord {b D : ℝ} (hg : SectorFloor G a e)
    (ha : 0 ≤ a) (x : Row 𝕜 (τ × σ)) (hb : 0 ≤ b) (r : τ)
    (hd : D ≤ ‖retain r x‖ * b) :
    max 0 (a * D - Real.sqrt (2 * (‖x‖ * b) * (‖x‖ * b - D))) ≤
      e * ‖x * G‖ * b := by
  let l := sector x r
  have hr : ‖x-l‖^2 + ‖retain r x‖^2 = ‖x‖^2 := sector_drop x r
  have hs : ‖x-l‖ * b ≤ Real.sqrt (2 * (‖x‖ * b) * (‖x‖ * b - D)) := by
    apply Real.le_sqrt_of_sq_le
    calc
      _ = ((‖x‖ * b)^2 - (‖retain r x‖ * b)^2) := by
        rw [mul_pow,eq_sub_of_add_eq hr,mul_pow,mul_pow]
        ring
      _ ≤ 2 * (‖x‖ * b) * (‖x‖ * b - ‖retain r x‖ * b) := by
        nlinarith [sq_nonneg (‖x‖ * b - ‖retain r x‖ * b)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left hd _) (by positivity)
  have he0 := hg.scale
  have hl : a * ‖retain r x‖ ≤ e * ‖x * G‖ + ‖x-l‖ := by
    calc
      _ ≤ e * ‖l * G‖ := hg.floor x r
      _ = e * ‖x * G - (x-l) * G‖ := by rw [Matrix.sub_mul,sub_sub_cancel]
      _ ≤ e * (‖x * G‖ + ‖(x-l) * G‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) he0
      _ ≤ _ := by rw [mul_add]; exact add_le_add_right (hg.contract (x-l)) _
  refine max_le (by positivity) (sub_le_iff_le_add.mpr ?_)
  apply (mul_le_mul_of_nonneg_left hd ha).trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hl hb).trans
  rw [add_mul]
  exact add_le_add_right hs _

omit [DecidableEq τ] in
theorem normrow (x : Row 𝕜 τ) : ‖Matrix.of (fun _ : Unit => fun i => ‖x () i‖)‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [row_sq]

omit [DecidableEq τ] in
theorem diagonal_pairing (u : Atom 𝕜 τ (τ × σ) (τ × σ)) :
    (∑ r, ∑ h, RCLike.re (u.x () r * (u.y () (r,h) * u.z () (r,h)))) ≤
    ∑ r, ‖u.x () r‖ * (‖retain r u.y‖ * ‖retain r u.z‖) := by
  apply sum_le_sum
  intro r _
  have hc : ∑ h, ‖u.y () (r,h)‖ * ‖u.z () (r,h)‖ ≤ ‖retain r u.y‖ * ‖retain r u.z‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,row_sq,row_sq]
    exact sum_mul_sq_le_sq_mul_sq univ (fun h => ‖u.y () (r,h)‖) (fun h => ‖u.z () (r,h)‖)
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro h _
  apply (RCLike.re_le_norm _).trans
  rw [norm_mul,norm_mul]

theorem sector_trade [Nonempty τ] (hf : Leverage F a d) (hg : SectorFloor G a e)
    (hh : SectorFloor H a f) (ha : 0 ≤ a)
    (u : Atom 𝕜 τ (τ × σ) (τ × σ)) :
    let D := ∑ r, ∑ h, RCLike.re (u.x () r * (u.y () (r,h) * u.z () (r,h)))
    D ≤ mass u ∧ max 0 (a * D - Real.sqrt (2 * mass u * (mass u - D))) ^ 3 ≤
      d * e * f * mass u ^ 2 * mass (push F G H u) := by
  intro D
  let X := Matrix.of (fun _ : Unit => fun i => ‖u.x () i‖)
  have heX : ‖X‖ = ‖u.x‖ := normrow u.x
  have hid : Function.Injective (id : τ → τ) := Function.injective_id
  obtain ⟨p,hp⟩ := peak X (blocks u.y) (blocks u.z) id id id hid hid
  obtain ⟨q,hq⟩ := peak (blocks u.y) X (blocks u.z) id id id hid hid
  obtain ⟨r,hr⟩ := peak (blocks u.z) X (blocks u.y) id id id hid hid
  simp only [blocks_norm,heX] at hp hq hr
  have hp' : D ≤ ‖u.x () p‖ * (‖u.y‖ * ‖u.z‖) := by
    apply (diagonal_pairing u).trans
    simpa [X,blocks] using hp
  have hq' : D ≤ ‖retain q u.y‖ * (‖u.x‖ * ‖u.z‖) := by
    apply (diagonal_pairing u).trans
    simpa [X,blocks,mul_left_comm,mul_comm,mul_assoc] using hq
  have hr' : D ≤ ‖retain r u.z‖ * (‖u.x‖ * ‖u.y‖) := by
    apply (diagonal_pairing u).trans
    simpa [X,blocks,mul_left_comm,mul_comm,mul_assoc] using hr
  obtain ⟨hw,h₁⟩ := hf.coord ha u.x (by positivity) p hp'
  have h₂ := hg.coord ha u.y (by positivity) q hq'
  have h₃ := hh.coord ha u.z (by positivity) r hr'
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

/-- No term-count bound, no dependence on scalar inputs, and no
target equations. Only the specified all-ones source tensor is needed. -/
theorem arbitrary [Nonempty τ] [DecidableEq σ] (hf : Leverage F a d)
    (hg : SectorFloor G a e) (hh : SectorFloor H a f) (ha : 0 ≤ a)
    (u : ρ → Atom 𝕜 τ (τ × σ) (τ × σ))
    (hu : value u = value (source (fun _ => (1:𝕜)))) :
    let N := (Fintype.card τ : ℝ) * Fintype.card σ
    N ≤ growth u ∧
    max 0 (a * N - Real.sqrt (2 * growth u * (growth u - N))) ^ 3 ≤
      d * e * f * growth u ^ 2 * growth (push F G H ∘ u) := by
  intro N
  let D t := ∑ r, ∑ h, RCLike.re ((u t).x () r * ((u t).y () (r,h) * (u t).z () (r,h)))
  have he : ∑ t, D t = N := by
    have coeff (r : τ) (h : σ) : ∑ t, RCLike.re ((u t).x () r *
        ((u t).y () (r,h) * (u t).z () (r,h))) = 1 := by
      have hh' := congrArg (fun M => M ((),(),()) (r,(r,h),(r,h))) hu
      rw [← map_sum]
      simpa [value_apply,source,basis,ite_mul,mul_ite] using congrArg RCLike.re hh'
    unfold D
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset ρ)) (t := (univ : Finset σ)),coeff]
    simp [N]
  rw [← he]
  have hw (t) := sector_trade hf hg hh ha (u t)
  exact ⟨sum_le_sum (fun t _ => (hw t).1),sum_trade a (d*e*f)
    (mul_nonneg (mul_nonneg hf.scale hg.scale) hh.scale) D
    (fun t => mass (u t)) (fun t => mass (push F G H (u t)))
    (fun t => by unfold mass; positivity) (fun t => by unfold mass; positivity)
    (fun t => (hw t).1) (fun t => (hw t).2)⟩

/-- For maps preserving the label on a leg, the pointwise coordinate
floor already implies the sector floor. -/
theorem disjoint {ι : Type*} [Fintype ι] [DecidableEq σ]
    {Y : Matrix (τ × σ) (σ × ι) 𝕜} (ha : 0 ≤ a)
    (hy : Leverage Y a e)
    (hs : ∀ r h k i, h ≠ k → Y (r,h) (k,i) = 0) : SectorFloor Y a e := by
  refine ⟨hy.scale,hy.contract,?_⟩
  intro x r
  have he (h : σ) (i : ι) :
      (sector x r * Y) () (h,i) = x () (r,h) * Y (r,h) (h,i) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single r]
    · rw [sum_eq_single h]
      · simp [sector]
      · intro k _ hne
        rw [hs r k h i hne,mul_zero]
      · simp
    · intro s _ hne
      simp [sector,Ne.symm hne]
    · simp
  have hb (h : σ) :
      ‖basis (𝕜 := 𝕜) (r,h) * Y‖^2 = ∑ i, ‖Y (r,h) (h,i)‖^2 := by
    rw [row_sq,Fintype.sum_prod_type,sum_eq_single h]
    · simp only [basis_mul]
    · intro k _ hk
      simp [basis_mul,hs r h k _ (Ne.symm hk)]
    · simp
  have he0 := hy.scale
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,row_sq,row_sq,Fintype.sum_prod_type,Finset.mul_sum,
    Finset.mul_sum univ _ (e^2)]
  apply sum_le_sum
  intro h _
  simp only [he,norm_mul,mul_pow,← Finset.mul_sum,retain,Matrix.of_apply]
  have hw := pow_le_pow_left₀ ha (hy.floor (r,h)) 2
  rw [mul_pow,hb] at hw
  apply (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans
  exact le_of_eq (by ring)

#print axioms sector_trade
#print axioms arbitrary
#print axioms disjoint
end
end GrowthShared
