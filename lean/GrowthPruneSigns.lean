import GrowthEmbedBudget
import GrowthPrune

/-! The diagonal sign columns are independent. Exactness therefore forces
any positive rescaling and thinning of the full construction to retain
the entire sign sector. -/

namespace GrowthPrune
open Matrix Finset GrowthExact GrowthDual GrowthEmbed
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

omit [Fintype ι] in
theorem packet (h : ι) (a b : Bool) (t : Signs.Labels ι) :
    Signs.X ι (some h,some h,some h) t +
      Signs.sign a * Signs.X ι (some h,none,none) t +
      Signs.sign b * Signs.X ι (none,some h,none) t +
      (Signs.sign a*Signs.sign b) * Signs.X ι (none,none,some h) t =
    if t=some (h,a,b) then 4*Signs.q else 0 := by
  cases t with
  | none => simp [Signs.X,Signs.D]
  | some t =>
    obtain ⟨i,u,v⟩ := t
    by_cases hi : h=i
    · subst i
      cases a <;> cases b <;> cases u <;> cases v <;>
        simp [Signs.X,Signs.factor,Signs.sign] <;> ring
    · simp [Signs.X,Signs.factor,hi,Ne.symm hi]

theorem signs_independent :
    LinearIndependent ℝ (fun t : Signs.Labels ι => fun z => Signs.X ι z t) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  have he (z : Signs.Rows ι) : ∑ t, f t * Signs.X ι z t = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      using congrFun hf z
  have hs (h : ι) (a b : Bool) : f (some (h,a,b)) = 0 := by
    have hu : ∑ t, f t * (Signs.X ι (some h,some h,some h) t +
        Signs.sign a * Signs.X ι (some h,none,none) t +
        Signs.sign b * Signs.X ι (none,some h,none) t +
        (Signs.sign a*Signs.sign b) * Signs.X ι (none,none,some h) t) = 0 := by
      simp only [mul_add,sum_add_distrib]
      simp_rw [mul_left_comm (f _) (Signs.sign a),
        mul_left_comm (f _) (Signs.sign b),mul_left_comm (f _) (Signs.sign a*Signs.sign b)]
      simp only [← Finset.mul_sum,he,mul_zero,add_zero]
    simp only [packet,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true] at hu
    exact (mul_eq_zero.mp hu).resolve_right (by unfold Signs.q; positivity)
  intro t
  cases t with
  | some t => obtain ⟨h,a,b⟩ := t; exact hs h a b
  | none =>
    have hh := he (none,none,none)
    rw [Fintype.sum_option,sum_eq_zero (by rintro ⟨h,a,b⟩ _; rw [hs,zero_mul])] at hh
    simpa [Signs.X,Signs.D] using hh

theorem signs_unique (f : Signs.Labels ι → ℝ)
    (hf : ∀ z, ∑ t, f t * Signs.X ι z t = Signs.T ι z ()) (u : Signs.Labels ι) :
    f u = Signs.w ι u () := by
  apply sub_eq_zero.mp
  apply (Fintype.linearIndependent_iff.mp signs_independent) (fun t => f t - Signs.w ι t ())
  ext z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,sub_mul,sum_sub_distrib,hf]
  rw [← Signs.exact_diagonal, Matrix.mul_apply]
  exact sub_eq_zero.mpr (sum_congr rfl fun _ _ => mul_comm _ _)

variable (A B C : τ → Mat ι) (s : Finset (Full ι τ)) (X Y Z : s → Mat ι)

theorem signs_weights (hr : 5 ≤ (Fintype.card ι : ℝ))
    (hid : ∑ i, term (X i) (Y i) (Z i) = 1)
    (hat : ∀ i : s, atom (X i) (Y i) (Z i) = atom (A' A i) (B' B i) (C' C i))
    (u : Signs.Labels ι) : ∃ h : Sum.inl u ∈ s, weights X Y Z ⟨_,h⟩ = Signs.w ι u () := by
  let f (t : Full ι τ) := if h : t ∈ s then weights X Y Z ⟨t,h⟩ else 0
  have hrep (z : Coord (Option ι)) :
      ∑ t, f t * dictionary (A' A) (B' B) (C' C) z t = target (Option ι) ℝ z () := by
    rw [← represent X Y Z hid, Matrix.mul_apply]
    symm
    apply Fintype.sum_of_injective (fun i : s => i.val) Subtype.val_injective
    · intro t ht
      have hh : t ∉ s := fun h => ht ⟨⟨t,h⟩,rfl⟩
      simp [f,hh]
    · intro i
      simp [f,dictionary,hat,coeff,mul_comm]
  have hf (z : Signs.Rows ι) : ∑ t, f (Sum.inl t) * Signs.X ι z t = Signs.T ι z () := by
    have hu := hrep (coord z)
    rw [Fintype.sum_sum_type] at hu
    simpa only [left_coord A B C hr,right_coord A B C,target_coord,
      mul_zero,sum_const_zero,add_zero] using hu
  have he := signs_unique _ hf u
  by_cases hn : Sum.inl u ∈ s
  · exact ⟨hn,by simpa [f,hn] using he⟩
  exfalso
  have hp : 0 < Signs.w ι u () := by
    cases u with
    | none => change 0 < (Fintype.card ι : ℝ)-1; linarith
    | some _ => change 0 < 2*Signs.q; unfold Signs.q; positivity
  exact hp.ne (by simpa [f,hn] using he)

theorem signs_required (hr : 5 ≤ (Fintype.card ι : ℝ))
    (hid : ∑ i, term (X i) (Y i) (Z i) = 1)
    (hat : ∀ i : s, atom (X i) (Y i) (Z i) = atom (A' A i) (B' B i) (C' C i))
    (u : Signs.Labels ι) : Sum.inl u ∈ s :=
  (signs_weights A B C s X Y Z hr hid hat u).choose

#print axioms signs_independent
#print axioms signs_required

/-- The distinguished coordinate survives every thinning which
keeps the original normalized atoms and the represented tensor. -/
theorem spike_survives [DecidableEq s] (hr : 5 ≤ (Fintype.card ι : ℝ))
    (hid : ∑ i, term (X i) (Y i) (Z i) = 1)
    (hat : ∀ i : s, atom (X i) (Y i) (Z i) = atom (A' A i) (B' B i) (C' C i)) :
    ∃ j : s, j.val = Sum.inl none ∧
      ∀ a : ℝ, 1/(Fintype.card ι : ℝ) ≤ a → a ≤ 1 →
        1/2 ≤ filtered X Y Z a j () := by
  have hall := signs_required A B C s X Y Z hr hid hat
  let j : s := ⟨Sum.inl none,hall none⟩
  let E := (incl ι τ).submatrix (fun i : s => i.val) id
  have he : E * Signs.e ι = basisLabel j := by
    ext i u
    have hh := congrArg (fun M => M i.val u) (incl_center (ι:=ι) (τ:=τ))
    rw [Matrix.mul_apply] at hh
    rw [Matrix.mul_apply]
    refine Eq.trans hh ?_
    have hi : i.val = Sum.inl none ↔ i = j := ⟨fun h => Subtype.ext h,
      fun h => congrArg Subtype.val h⟩
    simp only [basisLabel,Matrix.of_apply,hi]
  have hG : gram X Y Z * E = E * Signs.G ι := by
    ext i u
    refine Eq.trans ?_ (congrArg (fun M => M i.val u) (incl_gram A B C hr))
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Fintype.sum_of_injective (fun i : s => i.val) Subtype.val_injective
    · intro t ht
      have hh : t ≠ Sum.inl u := fun h => ht ⟨⟨_,hall u⟩,h.symm⟩
      simp [incl,hh]
    · intro k
      simp only [gram,Matrix.mul_apply,conjTranspose_apply,dictionary,Matrix.of_apply,hat,
        E, Matrix.submatrix_apply,id_eq]
  have hb : Eᴴ * response X Y Z = Signs.b ι := by
    ext u x
    refine Eq.trans ?_ (congrArg (fun M => M u x) (incl_response A B C hr))
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Fintype.sum_of_injective (fun i : s => i.val) Subtype.val_injective
    · intro t ht
      have hh : t ≠ Sum.inl u := fun h => ht ⟨⟨_,hall u⟩,h.symm⟩
      simp [incl,hh]
    · intro k
      simp only [response,Matrix.mul_apply,conjTranspose_apply,dictionary,Matrix.of_apply,hat,
        E, Matrix.submatrix_apply,id_eq]
  exact ⟨j,rfl,fun a ha ha' =>
    Signs.extension _ (posSemidef_conjTranspose_mul_self _) _ _ _ he hG hb a hr ha ha'⟩

#print axioms spike_survives

/-- The pointwise obstruction persists for independent real formulas.
The new label count and growth each cost at most n² + 3n − 3 extra.
The same coordinate works at every admissible budget R for the trimmed
family, including its own actual product count when that is ≤ n³/2. -/
theorem independent_spike (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hr : 5 ≤ (Fintype.card ι : ℝ)) :
    ∃ (d : Finset (Full ι τ)) (P Q U : d → Mat ι),
      Fintype.card d + 3 ≤ Fintype.card τ + Fintype.card (Option ι)^2 +
        3*Fintype.card (Option ι) ∧
      (∑ i, ‖P i‖ * ‖Q i‖ * ‖U i‖) + 3 ≤
        (∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) + (Fintype.card (Option ι) : ℝ)^2 +
          3*(Fintype.card (Option ι) : ℝ) ∧
      (∑ i, term (P i) (Q i) (U i)) = 1 ∧
      (∀ i, 0 < weights P Q U i) ∧
      LinearIndependent ℝ (fun i => atom (P i) (Q i) (U i)) ∧
      LinearIndependent ℝ (fun i => term (P i) (Q i) (U i)) ∧
      ∃ j : d, weights P Q U j = (Fintype.card (Option ι) : ℝ)-2 ∧
        ∀ [DecidableEq d] (R : ℝ), (Fintype.card d : ℝ) ≤ R →
          2*R ≤ (Fintype.card (Option ι) : ℝ)^3 →
          1/2 ≤ filtered P Q U (2*R/(Fintype.card (Option ι) : ℝ)^3) j () := by
  obtain ⟨d,P,Q,U,hd,he,hc,hp,hi,hat,hl⟩ :=
    formula _ _ _ (exact_full A B C hid)
  obtain ⟨h0,hw⟩ := signs_weights A B C d P Q U hr he hat none
  refine ⟨d,P,Q,U,?_,?_,he,hp,hi,hl,⟨Sum.inl none,h0⟩,?_,?_⟩
  · rw [← GrowthEmbed.count ι τ]
    exact Nat.add_le_add_right hd _
  · have hh : (Fintype.card (Full ι τ) : ℝ) + 3 =
        Fintype.card τ + (Fintype.card (Option ι) : ℝ)^2 +
          3*(Fintype.card (Option ι) : ℝ) := by exact_mod_cast GrowthEmbed.count ι τ
    linarith only [hh,hc,cost_sharp A B C hr]
  · rw [hw,Fintype.card_option,Nat.cast_add,Nat.cast_one]
    change (Fintype.card ι : ℝ)-1 = _
    ring
  intro inst R hR hsmall
  obtain ⟨j,hj,hsp⟩ := spike_survives A B C d P Q U hr he hat
  rw [← show j = (⟨Sum.inl none,h0⟩ : d) from Subtype.ext hj]
  have hn : 0 < (Fintype.card (Option ι) : ℝ) := by
    rw [Fintype.card_option,Nat.cast_add,Nat.cast_one]
    linarith
  have hn' : (Fintype.card (Option ι) : ℝ) ≤ 2*(Fintype.card ι : ℝ) := by
    rw [Fintype.card_option,Nat.cast_add,Nat.cast_one]
    linarith
  have hb : (Fintype.card (Option ι) : ℝ)^2 ≤ (Fintype.card d : ℝ) := by
    exact_mod_cast GrowthQuantitative.budget _ _ _ he
  apply hsp _ _ ((div_le_iff₀ (by positivity)).mpr (by simpa using hsmall))
  have hr' : 0 < (Fintype.card ι : ℝ) := by linarith
  rw [div_le_div_iff₀ hr' (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hn' (sq_nonneg (Fintype.card (Option ι) : ℝ)),
    mul_le_mul_of_nonneg_right (hb.trans hR) hr'.le]

#print axioms signs_weights
#print axioms independent_spike
end
end GrowthPrune
