import GrowthCrossBarrier

/-! Adding two coordinates to an arbitrary real multiplication formula.
Only the mixed-index products use the classical algorithm. -/
namespace GrowthCross.Extension
open GrowthExact GrowthTurn Matrix Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

abbrev K (ι : Type*) := ι ⊕ Fin 2
abbrev Tri (ι : Type*) := K ι × K ι × K ι

def mixed {ι : Type*} (p : Tri ι) : Bool :=
  !((p.1.isLeft == p.2.1.isLeft) && (p.1.isLeft == p.2.2.isLeft))

abbrev Edge (ι : Type*) := {p : Tri ι // mixed p}
abbrev Label (ι τ : Type*) := τ ⊕ Example.I ⊕ Edge ι

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

def left (X : Matrix ι ι ℝ) : Matrix (K ι) (K ι) ℝ := fromBlocks X 0 0 0

def right (ι : Type*) (X : Example.M) : Matrix (K ι) (K ι) ℝ := fromBlocks 0 0 0 X

def ux (p : Edge ι) := Matrix.single p.val.1 p.val.2.1 (1:ℝ)
def uy (p : Edge ι) := Matrix.single p.val.2.1 p.val.2.2 (1:ℝ)
def uz (p : Edge ι) := Matrix.single p.val.2.2 p.val.1 (1:ℝ)

def push (X : τ → Matrix ι ι ℝ) (Y : Example.I → Example.M)
    (Z : Edge ι → Matrix (K ι) (K ι) ℝ) : Label ι τ → Matrix (K ι) (K ι) ℝ :=
  Sum.elim (left ∘ X) (Sum.elim (right ι ∘ Y) Z)

def x (A : τ → Matrix ι ι ℝ) (δ : ℝ) := push A (Example.A δ) ux
def y (B : τ → Matrix ι ι ℝ) (δ : ℝ) := push B (Example.B δ) uy
def z (C : τ → Matrix ι ι ℝ) (δ : ℝ) := push C (Example.C δ) uz

omit [DecidableEq ι] in
theorem edge_count (ι : Type*) [Fintype ι] :
    Fintype.card (Edge ι) = 6 * (Fintype.card ι)^2 + 12 * Fintype.card ι := by
  classical
  have he : Fintype.card (Edge ι) = ∑ p : Tri ι, if mixed p then (1:ℕ) else 0 := by
    rw [← sum_filter]
    simp [Fintype.card_subtype, Edge]
  rw [he]
  simp only [Tri,K,Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp [mixed]
  ring

omit [Fintype ι] in
theorem single_term (p : Edge ι) : term (ux p) (uy p) (uz p) =
    Matrix.single p.val p.val 1 := by
  rcases p with ⟨⟨a,b,c⟩,hp⟩
  ext ⟨i,j,k⟩ ⟨l,m,n⟩ : 1
  simp only [term_apply,ux,uy,uz,Matrix.single_apply,Prod.mk.injEq,ite_mul,mul_ite,
    zero_mul,mul_zero,one_mul]
  split_ifs <;> first | rfl | tauto

theorem edge_entry (r c : Tri ι) :
    (∑ p : Edge ι, term (ux p) (uy p) (uz p)) r c =
      if mixed r then (1 : Matrix (Tri ι) (Tri ι) ℝ) r c else 0 := by
  simp only [Matrix.sum_apply,single_term]
  split
  next h =>
    rw [sum_eq_single (⟨r,h⟩ : Edge ι)]
    · simp [Matrix.single_apply,Matrix.one_apply]
    · intro p _ hp
      exact single_apply_of_row_ne (fun he => hp (Subtype.ext he)) _ _ _
    · simp
  next h =>
    exact sum_eq_zero fun p _ => single_apply_of_row_ne
      (fun he : p.val = r => h (he ▸ p.property)) _ _ _

theorem left_norm (X : Matrix ι ι ℝ) : ‖left X‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [GrowthAlignment.rowSquare,left,K,Fintype.sum_sum_type]

theorem right_norm (X : Example.M) : ‖right ι X‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [GrowthAlignment.rowSquare,right,K,Fintype.sum_sum_type]

theorem edge_norm (i j : K ι) : ‖Matrix.single i j (1:ℝ)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [GrowthAlignment.rowSquare,Matrix.single_apply, apply_ite norm,ite_pow,ite_and]

omit [DecidableEq ι] [Fintype τ] in
theorem right_crossing (A B C : τ → Example.M) (s t : τ) :
    crossing (right ι ∘ A) (right ι ∘ B) (right ι ∘ C) s t = crossing A B C s t := by
  simp [crossing,right,fromBlocks_multiply,Matrix.trace,Fintype.sum_sum_type,K]

variable (A B C : τ → Matrix ι ι ℝ) (δ : ℝ)

theorem growth_eq :
    ∑ i, growth (x A δ i) (y B δ i) (z C δ i) =
      (∑ i, growth (A i) (B i) (C i)) +
      ((∑ i, growth (Example.A δ i) (Example.B δ i) (Example.C δ i)) +
      (Fintype.card (Edge ι) : ℝ)) := by
  simp only [Label,Fintype.sum_sum_type,growth,x,y,z,push,Sum.elim_inl,Sum.elim_inr,
    Function.comp_apply,left_norm,right_norm,ux,uy,uz,edge_norm]
  simp

set_option maxHeartbeats 2600000 in
theorem exact_rule (h : Example.Small δ)
    (hid : ∑ i, term (A i) (B i) (C i) = 1) :
    ∑ i, term (x A δ i) (y B δ i) (z C δ i) = 1 := by
  have ha (i j k l m n : ι) :
      (∑ t, A t i m * (B t j n * C t k l)) = if i=l ∧ j=m ∧ k=n then 1 else 0 := by
    simpa only [Matrix.sum_apply,term_apply,Matrix.one_apply,Prod.mk.injEq] using
      congrArg (fun U => U (i,j,k) (l,m,n)) hid
  have hb (i j k l m n : Fin 2) :
      (∑ t, Example.A δ t i m * (Example.B δ t j n * Example.C δ t k l)) =
        if i=l ∧ j=m ∧ k=n then 1 else 0 := by
    simpa only [Matrix.sum_apply,term_apply,Matrix.one_apply,Prod.mk.injEq] using
      congrArg (fun U => U (i,j,k) (l,m,n)) (Example.exact_rule h)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type (α₁ := Example.I)]
  simp only [x,y,z,push,Sum.elim_inl,Sum.elim_inr,Function.comp_apply]
  ext ⟨i,j,k⟩ ⟨l,m,n⟩ : 1
  rw [Matrix.add_apply,Matrix.add_apply,edge_entry]
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;> cases n <;>
    simp [Matrix.sum_apply,term_apply,left,right,mixed,ha,hb,Matrix.one_apply]

variable [DecidableEq (Label ι τ)]
theorem cancellation_bound :
    cancellation (Example.A δ) (Example.B δ) (Example.C δ) ≤
      cancellation (τ := Label ι τ) (x A δ) (y B δ) (z C δ) := by
  let e : Example.I → Label ι τ := fun i => .inr (.inl i)
  have he : Function.Injective e := fun _ _ h' => Sum.inl.inj (Sum.inr.inj h')
  have hf (i j : Example.I) : crossing (x A δ) (y B δ) (z C δ) (e i) (e j) =
      crossing (Example.A δ) (Example.B δ) (Example.C δ) i j :=
    right_crossing (ι := ι) (Example.A δ) (Example.B δ) (Example.C δ) i j
  unfold cancellation
  classical
  let f (i j) := max 0 (-crossing (x A δ) (y B δ) (z C δ) i j)
  have hw (i) : ∑ j ∈ univ.erase i, max 0 (-crossing (Example.A δ)
      (Example.B δ) (Example.C δ) i j) ≤ ∑ t ∈ univ.erase (e i), f (e i) t := by
    have hu : (univ.erase i).image e ⊆ univ.erase (e i) := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      exact mem_erase.mpr ⟨he.ne (mem_erase.mp hk).1,mem_univ _⟩
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := f (e i)) hu
      (fun _ _ _ => le_max_left _ _))
    rw [sum_image he.injOn]
    simp only [f,hf,le_refl]
  apply (sum_le_sum (fun i _ => hw i)).trans
  rw [← sum_image (f := fun i => ∑ j ∈ univ.erase i, f i j) he.injOn]
  exact sum_le_univ_sum_of_nonneg fun _ => sum_nonneg fun _ _ => le_max_left _ _

omit [DecidableEq (Label ι τ)] in
theorem independent (h : Example.Small δ)
    (hi : LinearIndependent ℝ (fun i => term (A i) (B i) (C i))) :
    LinearIndependent ℝ (fun i => term (x A δ i) (y B δ i) (z C δ i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type (α₁ := Example.I)] at hg
  simp only [x,y,z,push,Sum.elim_inl,Sum.elim_inr,Function.comp_apply] at hg
  have he (p : Edge ι) : g (Sum.inr (Sum.inr p)) = 0 := by
    have hu := congrArg (fun T => T p.val p.val) hg
    simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.zero_apply,single_term] at hu
    have hl (t) : term (left (A t)) (left (B t)) (left (C t)) p.val p.val = 0 := by
      rcases p with ⟨⟨a,b,c⟩,hp⟩
      cases a <;> cases b <;> cases c <;> simp [mixed] at hp <;> simp [term_apply,left]
    have hr (t) : term (right ι (Example.A δ t)) (right ι (Example.B δ t))
        (right ι (Example.C δ t)) p.val p.val = 0 := by
      rcases p with ⟨⟨a,b,c⟩,hp⟩
      cases a <;> cases b <;> cases c <;> simp [mixed] at hp <;> simp [term_apply,right]
    rw [sum_eq_single p] at hu
    · simpa [hl,hr] using hu
    · intro i _ hne
      rw [single_apply_of_row_ne (fun h => hne (Subtype.ext h)),mul_zero]
    · simp
  simp only [he,zero_smul,sum_const_zero,add_zero] at hg
  rintro (i|i|p)
  · refine (Fintype.linearIndependent_iff.mp hi) (fun j => g (.inl j)) ?_ i
    ext ⟨r,s,t⟩ ⟨l,m,n⟩ : 1
    have hu := congrArg (fun T => T (.inl r,.inl s,.inl t) (.inl l,.inl m,.inl n)) hg
    simpa [Matrix.sum_apply,term_apply,left,right] using hu
  · refine (Fintype.linearIndependent_iff.mp (Example.independent_rule h))
      (fun j => g (.inr (.inl j))) ?_ i
    ext ⟨r,s,t⟩ ⟨l,m,n⟩ : 1
    have hu := congrArg (fun T => T (.inr r,.inr s,.inr t) (.inr l,.inr m,.inr n)) hg
    simpa [Matrix.sum_apply,term_apply,left,right] using hu
  · exact he p

/-- The extra count is 6n²+12n+10 and only the ten-product part
has variable cost. The output is independent whenever the input is. -/
theorem extend (h : Example.Small δ)
    (hid : ∑ i, term (A i) (B i) (C i) = 1) :
    let n := Fintype.card ι
    Fintype.card (K ι) = n+2 ∧
    Fintype.card (Label ι τ) = Fintype.card τ + (6*n^2+12*n+10) ∧
    (∑ i, term (x A δ i) (y B δ i) (z C δ i) = 1) ∧
    δ * ((∑ i, growth (x A δ i) (y B δ i) (z C δ i)) -
      (∑ i, growth (A i) (B i) (C i)) - (6*(n:ℝ)^2+12*n)) ≤ 75000 ∧
    1 ≤ δ^2 * cancellation (x A δ) (y B δ) (z C δ) ∧
    (LinearIndependent ℝ (fun i => term (A i) (B i) (C i)) →
      LinearIndependent ℝ (fun i => term (x A δ i) (y B δ i) (z C δ i))) := by
  intro n
  refine ⟨by simp [K,n],?_,exact_rule A B C δ h hid,?_,?_,independent A B C δ h⟩
  · simp only [Label,Example.I,Fintype.card_sum,Fintype.card_fin,edge_count,n]
    ring
  · rw [growth_eq,edge_count]
    push_cast
    unfold n
    simpa only [add_sub_cancel_left,add_sub_cancel_right] using
      (show δ * ((∑ i, growth (Example.A δ i) (Example.B δ i) (Example.C δ i))) ≤ 75000 from
        Example.growth_cap h)
  · exact (Example.mixed h).trans (mul_le_mul_of_nonneg_left
      (cancellation_bound A B C δ) (sq_nonneg _))

#print axioms extend
end
end GrowthCross.Extension
