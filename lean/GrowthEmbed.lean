import GrowthEmbedSigns
import GrowthQuantitative

/-! An exact full multiplication with a large coordinate of the filtered
response. Masking the first input along its diagonal costs no new labels.
The missing terms split into an off-diagonal family and the sign sector. -/

namespace GrowthEmbed
open Matrix Finset GrowthExact GrowthDual
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

abbrev Off (ι : Type*) := {p : Option ι × Option ι // p.1 ≠ p.2}
abbrev Full (ι τ : Type*) := Signs.Labels ι ⊕ (τ ⊕ Off ι)

theorem card_off (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Fintype.card (Off ι) = Fintype.card (Option ι)^2 - Fintype.card (Option ι) := by
  let e : {p : Option ι × Option ι // p.1 = p.2} ≃ Option ι :=
    { toFun := fun p => p.1.1
      invFun := fun i => ⟨(i,i),rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl p.2)
      right_inv := fun _ => rfl }
  exact (Fintype.card_subtype_compl (fun p : Option ι × Option ι => p.1=p.2)).trans
    (by rw [Fintype.card_congr e,Fintype.card_prod,sq])

theorem count (ι τ : Type*) [Fintype ι] [DecidableEq ι] [Fintype τ] :
    Fintype.card (Full ι τ) + 3 =
      Fintype.card τ + Fintype.card (Option ι)^2 + 3*Fintype.card (Option ι) := by
  have hn : Fintype.card (Option ι) ≤ Fintype.card (Option ι)^2 := by
    exact Nat.le_self_pow (by decide) _
  unfold Full
  rw [Fintype.card_sum,Fintype.card_sum,card_off]
  simp only [Signs.Labels,Fintype.card_prod,Fintype.card_option,Fintype.card_bool] at *
  omega

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

def mask (M : Mat ι) : Mat ι :=
  Matrix.of fun i j => if i=j then 0 else M i j

def unitAt (a b : Option ι) : Mat ι :=
  Matrix.of fun i j => if i=a ∧ j=b then 1 else 0

def oa (p : Off ι) := unitAt p.1.1 p.1.1
def ob (p : Off ι) := unitAt p.1.1 p.1.2
def oc (p : Off ι) := unitAt p.1.2 p.1.1

def A' (A : τ → Mat ι) : Full ι τ → Mat ι :=
  Sum.elim sa (Sum.elim (fun t => mask (A t)) oa)
def B' (B : τ → Mat ι) : Full ι τ → Mat ι :=
  Sum.elim sb (Sum.elim B ob)
def C' (C : τ → Mat ι) : Full ι τ → Mat ι :=
  Sum.elim sc (Sum.elim C oc)

omit [Fintype ι] in
theorem off_term (p : Off ι) (i j k l m n : Option ι) :
    term (oa p) (ob p) (oc p) (i,j,k) (l,m,n) =
      if i=p.1.1 ∧ j=p.1.1 ∧ k=p.1.2 then
        (1 : Matrix (Signs.Rows ι) (Signs.Rows ι) ℝ) (i,j,k) (l,m,n) else 0 := by
  simp only [term_apply,oa,ob,oc,unitAt,Matrix.of_apply,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

theorem off_sum (i j k l m n : Option ι) :
    ∑ p : Off ι, term (oa p) (ob p) (oc p) (i,j,k) (l,m,n) =
      if i=j ∧ i≠k then (1 : Matrix (Signs.Rows ι) (Signs.Rows ι) ℝ) (i,j,k) (l,m,n)
      else 0 := by
  simp only [off_term]
  split_ifs with h
  · rw [sum_eq_single (⟨(i,k),h.2⟩ : Off ι)]
    · simp [h.1]
    · intro p _ hp
      exact ite_eq_right fun he => hp (Subtype.ext (Prod.ext he.1.symm he.2.2.symm))
    · simp
  · apply sum_eq_zero
    intro p _
    apply ite_eq_right
    rintro ⟨hi,hj,hk⟩
    exact h ⟨hi.trans hj.symm,fun he => p.2 (hi.symm.trans (he.trans hk))⟩

variable (A B C : τ → Mat ι)

omit [Fintype ι] in
theorem masked_sum (hid : ∑ t, term (A t) (B t) (C t) = 1) (i j k l m n : Option ι) :
    ∑ t, term (mask (A t)) (B t) (C t) (i,j,k) (l,m,n) =
      if i=j then 0 else (1 : Matrix (Signs.Rows ι) (Signs.Rows ι) ℝ) (i,j,k) (l,m,n) := by
  have he := congrArg (fun M => M (i,j,k) (l,m,n)) hid
  simp only [Matrix.sum_apply,term_apply,Matrix.one_apply,Prod.mk.injEq,mask,Matrix.of_apply]
    at he ⊢
  by_cases hm : i=m
  · simp only [hm,ite_true,zero_mul,sum_const_zero]
    split_ifs <;> grind
  · simp only [ite_eq_right hm,he]
    split_ifs <;> grind

/-- All input coefficients of the padded family match the tensor. -/
theorem exact_full (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    ∑ t, term (A' A t) (B' B t) (C' C t) = 1 := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  rw [Matrix.sum_apply,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [A',B',C',Sum.elim_inl,Sum.elim_inr,sign_sum,off_sum,masked_sum A B C hid]
  by_cases hij : i=j
  · subst j
    by_cases hik : i=k <;> simp [hik]
  · simp [hij]

#print axioms count
#print axioms exact_full

theorem mask_norm (M : Mat ι) : ‖mask M‖ ≤ ‖M‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [GrowthAlignment.rowSquare,GrowthAlignment.rowSquare]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases h : i=j
  · simp [mask,h,sq_nonneg]
  · simp [mask,h]

theorem unit_norm (i j : Option ι) : ‖unitAt i j‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [GrowthAlignment.rowSquare,sum_eq_single i]
  · simp [unitAt]
  · intro l _ hl
    simp [unitAt,hl]
  · simp

theorem signs_cost (hr : 5 ≤ (Fintype.card ι : ℝ)) :
    ∑ t : Signs.Labels ι, ‖sa t‖ * ‖sb t‖ * ‖sc t‖ =
      (Fintype.card ι : ℝ)-1 + (Fintype.card ι : ℝ) * (8*Signs.q) := by
  change ∑ t : Signs.Labels ι, growth (sa t) (sb t) (sc t) = _
  simp only [sign_growth hr,Signs.Labels,Fintype.sum_option,Signs.w,Matrix.of_apply]
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem cost (hr : 5 ≤ (Fintype.card ι : ℝ)) :
    ∑ t, ‖A' A t‖ * ‖B' B t‖ * ‖C' C t‖ ≤
      (∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) + (Fintype.card (Option ι) : ℝ)^2 +
        4*(Fintype.card (Option ι) : ℝ) := by
  have hm : ∑ t, ‖mask (A t)‖ * ‖B t‖ * ‖C t‖ ≤ ∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖ := by
    refine sum_le_sum fun t _ => ?_
    gcongr
    exact mask_norm _
  have hn : Fintype.card (Option ι) ≤ Fintype.card (Option ι)^2 :=
    Nat.le_self_pow (by decide) _
  have hq : 8*Signs.q ≤ 4 := by
    unfold Signs.q
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [A',B',C',Sum.elim_inl,Sum.elim_inr,signs_cost hr,
    oa,ob,oc,unit_norm,sum_const,card_univ,nsmul_eq_mul,mul_one,card_off,
    Nat.cast_sub hn,Nat.cast_pow]
  rw [Fintype.card_option,Nat.cast_add,Nat.cast_one]
  linarith only [hm,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))]

#print axioms cost

omit [Fintype τ] in
theorem center_pos (hr : 5 ≤ (Fintype.card ι : ℝ)) :
    0 < weights (A' A) (B' B) (C' C) (Sum.inl none) := by
  change 0 < growth (sa (none : Signs.Labels ι)) (sb none) (sc none)
  rw [sign_growth hr]
  change 0 < (Fintype.card ι : ℝ)-1
  linarith

omit [Fintype τ] in
theorem left_coord (hr : 5 ≤ (Fintype.card ι : ℝ)) (t : Signs.Labels ι)
    (x : Signs.Rows ι) :
    dictionary (A' A) (B' B) (C' C) (coord x) (Sum.inl t) = Signs.X ι x t :=
  sign_atom hr t x

omit [Fintype τ] in
theorem left_off (t : Signs.Labels ι) (z : Coord (Option ι)) (hz : coord z.1 ≠ z) :
    dictionary (A' A) (B' B) (C' C) z (Sum.inl t) = 0 :=
  sign_atom_off t z hz

omit [Fintype τ] in
theorem right_coord (t : τ ⊕ Off ι) (x : Signs.Rows ι) :
    dictionary (A' A) (B' B) (C' C) (coord x) (Sum.inr t) = 0 := by
  obtain ⟨i,j,k⟩ := x
  change atom _ _ _ (i,j,k) (k,i,j) = 0
  rw [atom,Matrix.smul_apply,term_apply]
  cases t with
  | inl t => simp [A',mask]
  | inr p =>
    have hp := p.2
    simp only [A',B',C',Sum.elim_inr,oa,ob,oc,unitAt,Matrix.of_apply]
    split_ifs <;> simp
    grind

omit [Fintype τ] in
theorem response_left (hr : 5 ≤ (Fintype.card ι : ℝ)) (t : Signs.Labels ι) :
    response (A' A) (B' B) (C' C) (Sum.inl t) () = Signs.b ι t () := by
  rw [response,Matrix.mul_apply,Signs.b,Matrix.mul_apply]
  rw [sum_on _ (by intro z hz; simp only [conjTranspose_apply,left_off A B C t z hz,star_zero,zero_mul])]
  simp only [conjTranspose_apply,left_coord A B C hr,target_coord]

omit [Fintype τ] in
theorem gram_left (hr : 5 ≤ (Fintype.card ι : ℝ)) (t : Full ι τ) (u : Signs.Labels ι) :
    gram (A' A) (B' B) (C' C) t (Sum.inl u) =
      Sum.elim (fun v => Signs.G ι v u) (fun _ => 0) t := by
  rw [gram,Matrix.mul_apply,sum_on _ (by intro z hz; rw [left_off A B C u z hz,mul_zero])]
  cases t with
  | inl t =>
    rw [Sum.elim_inl,Signs.G,Matrix.mul_apply]
    simp only [conjTranspose_apply,left_coord A B C hr]
  | inr t =>
    simp only [conjTranspose_apply,right_coord A B C,star_zero,zero_mul,
      sum_const_zero,Sum.elim_inr]

variable [DecidableEq τ]

def incl (ι τ : Type*) [DecidableEq ι] [DecidableEq τ] :
    Matrix (Full ι τ) (Signs.Labels ι) ℝ :=
  Matrix.of fun i t => if i=Sum.inl t then 1 else 0

omit [Fintype τ] in
theorem incl_center :
    incl ι τ * Signs.e ι = basisLabel (Sum.inl none) := by
  ext i u
  simp [incl,Signs.e,basisLabel,Matrix.mul_apply,mul_ite]

theorem incl_response (hr : 5 ≤ (Fintype.card ι : ℝ)) :
    (incl ι τ)ᴴ * response (A' A) (B' B) (C' C) = Signs.b ι := by
  ext t u
  cases u
  simp [Matrix.mul_apply,incl,ite_mul,response_left A B C hr]

theorem incl_gram (hr : 5 ≤ (Fintype.card ι : ℝ)) :
    gram (A' A) (B' B) (C' C) * incl ι τ = incl ι τ * Signs.G ι := by
  ext t u
  rw [Matrix.mul_apply,Matrix.mul_apply]
  cases t <;> simp [incl,mul_ite,ite_mul,gram_left A B C hr]

theorem spike (s : ℝ) (hr : 5 ≤ (Fintype.card ι : ℝ))
    (hs : 1/(Fintype.card ι : ℝ) ≤ s) (hs' : s ≤ 1) :
    1/2 ≤ filtered (A' A) (B' B) (C' C) s (Sum.inl none) () :=
  Signs.extension _ (posSemidef_conjTranspose_mul_self _) _ _ _ incl_center
    (incl_gram A B C hr) (incl_response A B C hr) s hr hs hs'

#print axioms center_pos
#print axioms incl_gram
#print axioms spike
end
end GrowthEmbed
