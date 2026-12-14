import GrowthHeavyEmbed

/-! The exceptional packet survives independent thinning. -/
namespace GrowthHeavy
open Matrix GrowthSpectral GrowthDual GrowthFrame Finset GrowthEmbed GrowthExact
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

theorem packet (h : Option ι) (a b : Bool) (t : Labels ι) :
    X ι (some h,some h,some h) t +
      (Signs.sign a*d h^2) * X ι (some h,none,none) t +
      (Signs.sign b*d h^2) * X ι (none,some h,none) t +
      (Signs.sign a*Signs.sign b*d h^2) * X ι (none,none,some h) t =
    if t=some (h,a,b) then 4*q h * d h^3 else 0 := by
  cases t with
  | none => simp [X,Signs.D]
  | some t =>
    obtain ⟨i,u,v⟩ := t
    by_cases hi : h=i
    · subst i
      cases a <;> cases b <;> cases u <;> cases v <;>
        simp [X,Signs.factor,Signs.sign] <;> ring
    · simp [X,Signs.factor,hi,Ne.symm hi]

theorem signs_independent :
    LinearIndependent ℝ (fun t : Labels ι => fun z => X ι z t) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  have he (z : Rows ι) : ∑ t, f t * X ι z t = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      using congrFun hf z
  have hs (h : Option ι) (a b : Bool) : f (some (h,a,b)) = 0 := by
    have hu : ∑ t, f t * (X ι (some h,some h,some h) t +
        (Signs.sign a*d h^2) * X ι (some h,none,none) t +
        (Signs.sign b*d h^2) * X ι (none,some h,none) t +
        (Signs.sign a*Signs.sign b*d h^2) * X ι (none,none,some h) t) = 0 := by
      simp only [mul_add,sum_add_distrib]
      simp_rw [mul_left_comm (f _) (Signs.sign a*d h^2),
        mul_left_comm (f _) (Signs.sign b*d h^2),mul_left_comm (f _) (Signs.sign a*Signs.sign b*d h^2)]
      simp only [← Finset.mul_sum,he,mul_zero,add_zero]
    simp only [packet,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true] at hu
    exact (mul_eq_zero.mp hu).resolve_right (by have := q_pos h; have := d_pos h; positivity)
  intro t
  cases t with
  | some t => obtain ⟨h,a,b⟩ := t; exact hs h a b
  | none =>
    have hh := he (none,none,none)
    rw [Fintype.sum_option,sum_eq_zero (by rintro ⟨h,a,b⟩ _; rw [hs,zero_mul])] at hh
    simpa [X,Signs.D] using hh

theorem signs_unique (f : Labels ι → ℝ)
    (hf : ∀ z, ∑ t, f t * X ι z t = Signs.T (Option ι) z ()) (u : Labels ι) :
    f u = w ι u () := by
  apply sub_eq_zero.mp
  apply (Fintype.linearIndependent_iff.mp signs_independent) (fun t => f t - w ι t ())
  ext z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,sub_mul,sum_sub_distrib,hf]
  rw [← exact_diagonal, Matrix.mul_apply]
  exact sub_eq_zero.mpr (sum_congr rfl fun _ _ => mul_comm _ _)

variable (A B C : τ → Mat (Option ι)) (s : Finset (Full (Option ι) τ)) (P Q U : s → Mat (Option ι))

omit [DecidableEq τ] in
theorem signs_weights
    (hid : ∑ i, term (P i) (Q i) (U i) = 1)
    (hat : ∀ i : s, atom (P i) (Q i) (U i) = atom (A' A i) (B' B i) (C' C i))
    (u : Labels ι) : ∃ h : Sum.inl u ∈ s, weights P Q U ⟨_,h⟩ = w ι u () := by
  classical
  let f (t : Full (Option ι) τ) := if h : t ∈ s then weights P Q U ⟨t,h⟩ else 0
  have hrep (z : Coord (Side ι)) :
      ∑ t, f t * dictionary (A' A) (B' B) (C' C) z t = target (Side ι) ℝ z () := by
    rw [← represent P Q U hid, Matrix.mul_apply]
    symm
    apply Fintype.sum_of_injective (fun i : s => i.val) Subtype.val_injective
    · intro t ht
      have hh : t ∉ s := fun h => ht ⟨⟨t,h⟩,rfl⟩
      simp [f,hh]
    · intro i
      simp [f,dictionary,hat,coeff,mul_comm]
  have hf (z : Rows ι) : ∑ t, f (Sum.inl t) * X ι z t = Signs.T (Option ι) z () := by
    have hu := hrep (coord z)
    rw [Fintype.sum_sum_type] at hu
    simpa only [left_coord A B C,right_coord A B C,target_coord,
      mul_zero,sum_const_zero,add_zero] using hu
  have he := signs_unique _ hf u
  by_cases hn : Sum.inl u ∈ s
  · exact ⟨hn,by simpa [f,hn] using he⟩
  exfalso
  exact (w_pos u).ne (by simpa [f,hn] using he)

omit [DecidableEq τ] in
theorem signs_required
    (hid : ∑ i, term (P i) (Q i) (U i) = 1)
    (hat : ∀ i : s, atom (P i) (Q i) (U i) = atom (A' A i) (B' B i) (C' C i))
    (u : Labels ι) : Sum.inl u ∈ s :=
  (signs_weights A B C s P Q U hid hat u).choose

#print axioms signs_independent
#print axioms signs_required

/-- The distinguished coordinate survives every thinning which
keeps the original normalized atoms and the represented tensor. -/
theorem spike_survives [DecidableEq s]
    (hid : ∑ i, term (P i) (Q i) (U i) = 1)
    (hat : ∀ i : s, atom (P i) (Q i) (U i) = atom (A' A i) (B' B i) (C' C i)) :
    ∃ j : s, j.val = Sum.inl none ∧
      ∀ a : ℝ, 0 < (Fintype.card ι : ℝ) → 0 < a → 1024 ≤ (Fintype.card ι : ℝ)*a → a ≤ 1/8 →
        1/2 ≤ filtered P Q U a j () := by
  have hall := signs_required A B C s P Q U hid hat
  let j : s := ⟨Sum.inl none,hall none⟩
  let E := (incl (Option ι) τ).submatrix (fun i : s => i.val) id
  have he : E * Signs.e (Option ι) = basisLabel j := by
    ext i u
    have hh := congrArg (fun M => M i.val u) (incl_center (ι:=Option ι) (τ:=τ))
    rw [Matrix.mul_apply] at hh
    rw [Matrix.mul_apply]
    refine Eq.trans hh ?_
    have hi : i.val = Sum.inl none ↔ i = j := ⟨fun h => Subtype.ext h,
      fun h => congrArg Subtype.val h⟩
    simp only [basisLabel,Matrix.of_apply,hi]
  have hG : gram P Q U * E = E * G ι := by
    ext i u
    refine Eq.trans ?_ (congrArg (fun M => M i.val u) (incl_gram A B C))
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Fintype.sum_of_injective (fun i : s => i.val) Subtype.val_injective
    · intro t ht
      have hh : t ≠ Sum.inl u := fun h => ht ⟨⟨_,hall u⟩,h.symm⟩
      simp [incl,hh]
    · intro k
      simp only [gram,Matrix.mul_apply,conjTranspose_apply,dictionary,Matrix.of_apply,hat,
        E, Matrix.submatrix_apply,id_eq]
  have hb : Eᴴ * GrowthDual.response P Q U = b ι := by
    ext u x
    refine Eq.trans ?_ (congrArg (fun M => M u x) (incl_response A B C))
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Fintype.sum_of_injective (fun i : s => i.val) Subtype.val_injective
    · intro t ht
      have hh : t ≠ Sum.inl u := fun h => ht ⟨⟨_,hall u⟩,h.symm⟩
      simp [incl,hh]
    · intro k
      simp only [GrowthDual.response,Matrix.mul_apply,conjTranspose_apply,dictionary,Matrix.of_apply,hat,
        E, Matrix.submatrix_apply,id_eq]

  refine ⟨j,rfl,?_⟩
  intro a hr ha hbig hsmall
  have hh : (gram P Q U).PosSemidef := posSemidef_conjTranspose_mul_self _
  have hg : (G ι).PosSemidef := posSemidef_conjTranspose_mul_self _
  have hc := low_intertwine hh hg E 1 a zero_lt_one (by rwa [one_smul])
  rw [one_mul] at hc
  have hd := congrArg Matrix.conjTranspose hc
  rw [conjTranspose_mul,low_adj,conjTranspose_mul,low_adj] at hd
  have hej (v : Matrix s Unit ℝ) : v j () = (Eᴴ*v) none () := by
    have hu := congrArg (fun M => (Mᴴ*v) () ()) he
    rw [conjTranspose_mul,Matrix.mul_assoc] at hu
    simpa [Signs.e,basisLabel,Matrix.mul_apply,ite_mul] using hu.symm
  change 1/2 ≤ (low hh a * GrowthDual.response P Q U) j ()
  rw [hej (low hh a * GrowthDual.response P Q U), ← Matrix.mul_assoc,hd,Matrix.mul_assoc,hb]
  exact spike a hr ha hbig hsmall

#print axioms signs_weights
#print axioms spike_survives
end
end GrowthHeavy
