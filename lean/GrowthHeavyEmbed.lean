import GrowthHeavySpike

/-! Full matrix multiplication embedding of the heavy sign packet. -/
namespace GrowthHeavy
open Matrix GrowthSpectral GrowthDual GrowthFrame Finset GrowthEmbed GrowthExact
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

def sa (t : Labels ι) : Mat (Option ι) :=
  Matrix.diagonal fun i => w ι t () * match t with
    | none => -(if i=none then 1 else 0)
    | some (h,a,_) => q h * Signs.factor h (Signs.sign a*d h) i

def sb (t : Labels ι) : Mat (Option ι) :=
  Matrix.diagonal fun j => match t with
    | none => if j=none then 1 else 0
    | some (h,_,b) => Signs.factor h (Signs.sign b*d h) j

def sc (t : Labels ι) : Mat (Option ι) :=
  Matrix.diagonal fun k => match t with
    | none => if k=none then 1 else 0
    | some (h,a,b) => Signs.factor h (Signs.sign a * Signs.sign b*d h) k

theorem sign_coord (t : Labels ι) (z : Rows ι) :
    term (sa t) (sb t) (sc t) (coord z).1 (coord z).2 = w ι t () * X ι z t := by
  obtain ⟨i,j,k⟩ := z
  change term _ _ _ (i,j,k) (k,i,j) = _
  rw [term_apply]
  cases t with
  | none =>
    by_cases hi : i=none <;> by_cases hj : j=none <;> by_cases hk : k=none <;>
      simp [sa,sb,sc,X,Signs.D,hi,hj,hk]
  | some t =>
    obtain ⟨h,a,b⟩ := t
    simp [sa,sb,sc,X,mul_assoc]

theorem sign_off (t : Labels ι) (z : Coord (Side ι)) (hz : coord z.1 ≠ z) :
    term (sa t) (sb t) (sc t) z.1 z.2 = 0 := by
  obtain ⟨⟨i,j,k⟩,l,m,n⟩ := z
  change term _ _ _ (i,j,k) (l,m,n) = _
  rw [term_apply]
  by_cases hi : i=m
  · by_cases hj : j=n
    · by_cases hk : k=l
      · exact (hz (by subst m n l; rfl)).elim
      · simp [sc,hk]
    · simp [sb,hj]
  · simp [sa,hi]

theorem sign_growth (t : Labels ι) :
    growth (sa t) (sb t) (sc t) = w ι t () := by
  unfold growth
  apply (sq_eq_sq₀ (by positivity) ((w_pos t).le)).mp
  rw [← GrowthCut.term_norm, GrowthAlignment.rowSquare, ← Fintype.sum_prod_type']
  rw [sum_on (fun z : Coord (Side ι) => ‖term (sa t) (sb t) (sc t) z.1 z.2‖^2)
      (by intro z hz; simp [sign_off t z hz])]
  simp only [sign_coord, Real.norm_eq_abs,sq_abs,mul_pow,←Finset.mul_sum,
    column_norm,mul_one]

theorem sign_atom (t : Labels ι) (z : Rows ι) :
    atom (sa t) (sb t) (sc t) (coord z).1 (coord z).2 = X ι z t := by
  have hp := w_pos t
  rw [atom,Matrix.smul_apply,sign_growth,sign_coord]
  exact inv_mul_cancel_left₀ hp.ne' _

theorem sign_atom_off (t : Labels ι) (z : Coord (Side ι)) (hz : coord z.1 ≠ z) :
    atom (sa t) (sb t) (sc t) z.1 z.2 = 0 := by
  rw [atom,Matrix.smul_apply,sign_off t z hz,smul_zero]

theorem sign_sum (i j k l m n : Side ι) :
    ∑ t : Labels ι, term (sa t) (sb t) (sc t) (i,j,k) (l,m,n) =
      if i=j ∧ j=k then (1 : Matrix (Rows ι) (Rows ι) ℝ) (i,j,k) (l,m,n)
      else 0 := by
  by_cases hz : (k,i,j) = (l,m,n)
  · obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj hz |>.imp_right Prod.mk.inj
    have hh : ∑ t : Labels ι, term (sa t) (sb t) (sc t) (i,j,k) (k,i,j) =
        (1 : Matrix (Rows ι) (Rows ι) ℝ) (i,j,k) (k,i,j) := by
      change ∑ t : Labels ι, term (sa t) (sb t) (sc t) (coord (i,j,k)).1
          (coord (i,j,k)).2 = target (Side ι) ℝ (coord (i,j,k)) ()
      rw [target_coord, ← exact_diagonal, Matrix.mul_apply]
      exact sum_congr rfl fun t _ => (sign_coord t _).trans (mul_comm _ _)
    rw [hh]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> grind
  · rw [sum_eq_zero (fun t _ => sign_off t ((i,j,k),l,m,n)
      (fun he => hz (congrArg Prod.snd he)))]
    simp only [Matrix.one_apply, Prod.mk.injEq] at *
    split_ifs <;> grind

def A' (A : τ → Mat (Option ι)) : Full (Option ι) τ → Mat (Option ι) :=
  Sum.elim sa (Sum.elim (fun t => mask (A t)) oa)
def B' (B : τ → Mat (Option ι)) : Full (Option ι) τ → Mat (Option ι) :=
  Sum.elim sb (Sum.elim B ob)
def C' (C : τ → Mat (Option ι)) : Full (Option ι) τ → Mat (Option ι) :=
  Sum.elim sc (Sum.elim C oc)

variable (A B C : τ → Mat (Option ι))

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

omit [Fintype τ] in
theorem left_coord (t : Labels ι)
    (x : Rows ι) :
    dictionary (A' A) (B' B) (C' C) (coord x) (Sum.inl t) = X ι x t :=
  sign_atom t x

omit [Fintype τ] in
theorem left_off (t : Labels ι) (z : Coord (Side ι)) (hz : coord z.1 ≠ z) :
    dictionary (A' A) (B' B) (C' C) z (Sum.inl t) = 0 :=
  sign_atom_off t z hz

omit [Fintype τ] in
theorem right_coord (t : τ ⊕ Off (Option ι)) (x : Rows ι) :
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
theorem response_left (t : Labels ι) :
    GrowthDual.response (A' A) (B' B) (C' C) (Sum.inl t) () = b ι t () := by
  rw [GrowthDual.response,Matrix.mul_apply,b,Matrix.mul_apply]
  rw [sum_on _ (by intro z hz; simp only [conjTranspose_apply,left_off A B C t z hz,star_zero,zero_mul])]
  simp only [conjTranspose_apply,left_coord A B C,target_coord]

omit [Fintype τ] in
theorem gram_left (t : Full (Option ι) τ) (u : Labels ι) :
    gram (A' A) (B' B) (C' C) t (Sum.inl u) =
      Sum.elim (fun v => G ι v u) (fun _ => 0) t := by
  rw [gram,Matrix.mul_apply,sum_on _ (by intro z hz; rw [left_off A B C u z hz,mul_zero])]
  cases t with
  | inl t =>
    rw [Sum.elim_inl,G,Matrix.mul_apply]
    simp only [conjTranspose_apply,left_coord A B C]
  | inr t =>
    simp only [conjTranspose_apply,right_coord A B C,star_zero,zero_mul,
      sum_const_zero,Sum.elim_inr]

variable [DecidableEq τ]

theorem incl_response :
    (incl (Option ι) τ)ᴴ * GrowthDual.response (A' A) (B' B) (C' C) = b ι := by
  ext t u
  cases u
  simp [Matrix.mul_apply,incl,ite_mul,response_left A B C]

theorem incl_gram :
    gram (A' A) (B' B) (C' C) * incl (Option ι) τ = incl (Option ι) τ * G ι := by
  ext t u
  rw [Matrix.mul_apply,Matrix.mul_apply]
  cases t <;> simp [incl,mul_ite,ite_mul,gram_left A B C]


#print axioms exact_full
#print axioms incl_gram
#print axioms incl_response
end
end GrowthHeavy
