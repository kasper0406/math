import GrowthVolumeStep

/-! Simultaneous selection by maximizing a product of three Gram determinants. -/
namespace GrowthVolume
open Matrix GrowthFrame GrowthExact GrowthSpreadNext GrowthFront Finset
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι]
    {J : Type} [Fintype J] [DecidableEq J]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)

variable (A B C : τ → Matrix ι ι 𝕜)
def volume (f : J → τ) : ℝ := sqvol A f * sqvol B f * sqvol C f

def lengths (f : J → τ) (t : τ) : ℝ :=
  ‖applyP (away A f) (A t)‖ * ‖applyP (away B f) (B t)‖ * ‖applyP (away C f) (C t)‖

omit [DecidableEq ι] in
theorem pos (f : J → τ) :
    0 < volume A B C f ↔ 0 < sqvol A f ∧ 0 < sqvol B f ∧ 0 < sqvol C f := by
  unfold volume sqvol
  rw [← norm_mul,← norm_mul]
  simp only [norm_pos_iff,ne_eq,mul_eq_zero,not_or,and_assoc]

variable {m : ℕ}

theorem gain (f : Fin m → τ) (h : 0 < volume A B C f) (t : τ) :
    volume A B C (Sum.elim (fun _ : Unit => t) f) =
      volume A B C f * (lengths A B C f t)^2 := by
  obtain ⟨ha,hb,hc⟩ := (pos A B C _).mp h
  rw [volume,extend A f ha,extend B f hb,extend C f hc,volume,lengths]
  ring

omit [DecidableEq ι] in
theorem transport {I : Type} [DecidableEq I] [Fintype I] (f : J → τ) (e : I ≃ J) :
    volume A B C (f ∘ e) = volume A B C f := by
  simp only [volume,sqvol_equiv]

variable (hit : τ → Prop) (β : ℝ)

/-- The hypothesis only needs good residuals for tuples of positive volume. -/
def Supply (m : ℕ) : Prop :=
  ∀ k : ℕ, k < m → ∀ f : Fin k → τ, 0 < volume A B C f →
    ∃ t, hit t ∧ β < lengths A B C f t

theorem feasible (hb : 0 < β) (hs : Supply A B C hit β m) :
    ∃ f : Fin m → τ, (∀ i, hit (f i)) ∧ 0 < volume A B C f := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i, by simp [volume,sqvol]⟩
  | succ k ih =>
    obtain ⟨f,hf,hp⟩ := ih (fun l hl => hs l (Nat.lt_succ_of_lt hl))
    obtain ⟨t,ht,hu⟩ := hs k (Nat.lt_succ_self k) f hp
    let a := Sum.elim (fun _ : Unit => t) f
    refine ⟨a ∘ (pivot 0).symm,?_,?_⟩
    · intro i
      change hit (a ((pivot 0).symm i))
      cases (pivot (0 : Fin (k+1))).symm i with
      | inl => exact ht
      | inr j => exact hf j
    rw [transport]
    exact (gain A B C f hp t).symm ▸ mul_pos hp (sq_pos_of_pos (hb.trans hu))

variable [Fintype τ]

theorem select (hb : 0 < β) (hs : Supply A B C hit β (m+1)) :
    ∃ f : Fin (m+1) → τ, (∀ i, hit (f i)) ∧ 0 < volume A B C f ∧
      ∀ i, β < lengths A B C (f ∘ i.succAbove) (f i) := by
  classical
  obtain ⟨a,ha,hv⟩ := feasible A B C hit β hb hs
  let S := univ.filter (fun f : Fin (m+1) → τ => ∀ i, hit (f i))
  have ha' : a ∈ S := mem_filter.mpr ⟨mem_univ _,ha⟩
  obtain ⟨f,hf,hmax⟩ := S.exists_max_image (volume A B C) ⟨a,ha'⟩
  have hp := hv.trans_le (hmax _ ha')
  have hf' := (mem_filter.mp hf).2
  refine ⟨f,hf',hp,?_⟩
  intro i
  let b := f ∘ i.succAbove
  have hb' : 0 < volume A B C b := by
    obtain ⟨hx,hy,hz⟩ := (pos A B C _).mp hp
    exact (pos A B C _).mpr ⟨sqvol_inj A f hx _ i.succAbove_right_injective,
      sqvol_inj B f hy _ i.succAbove_right_injective,sqvol_inj C f hz _ i.succAbove_right_injective⟩
  obtain ⟨t,ht,hu⟩ := hs m (Nat.lt_succ_self m) b hb'
  let g := Sum.elim (fun _ : Unit => t) b
  have hg : g ∘ (pivot i).symm ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,fun j => ?_⟩
    change hit (g ((pivot i).symm j))
    cases (pivot i).symm j with
    | inl => exact ht
    | inr l => exact hf' _
  have hm := hmax _ hg
  have he : f ∘ pivot i = Sum.elim (fun _ : Unit => f i) b := by
    funext x
    cases x <;> simp [b,pivot_left,pivot_right]
  rw [transport,← transport A B C f (pivot i),he,gain A B C b hb' (f i)] at hm
  unfold g at hm
  rw [gain A B C b hb' t] at hm
  exact hu.trans_le (le_of_sq_le_sq (le_of_mul_le_mul_left hm hb') (by unfold lengths; positivity))

#print axioms select

end
end GrowthVolume
