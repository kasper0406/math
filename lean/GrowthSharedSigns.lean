import GrowthSharedNorm

/-! Four sign patterns produce a recomposition whose relative
excess is linear in the projection leverage. -/
namespace GrowthShared
open Matrix Finset GrowthGadget
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 I J K A B C τ ρ : Type*} [RCLike 𝕜]
  [Fintype I] [Fintype J] [Fintype K] [Fintype A] [Fintype B] [Fintype C]
  [Fintype τ] [Fintype ρ] [DecidableEq A] [DecidableEq B] [DecidableEq C]

def change (b : Bool) (x y : Row 𝕜 I) : Row 𝕜 I := if b then x+y else x-y

theorem Orthogonal.plus {F : Matrix I A 𝕜} {U : Matrix A I 𝕜}
    (hf : Orthogonal F U) (x : Row 𝕜 I) :
    ‖x + x * F * U‖^2 = ‖x‖^2 + 3 * ‖x * F * U‖^2 := by
  rw [Matrix.mul_assoc]
  let P := F * U
  have ha : Pᴴ = P := hf.hermitian
  have hi : P * P = P := hf.idempotent
  have hx : x * (x * P)ᴴ = (x * P) * (x * P)ᴴ := by
    rw [conjTranspose_mul,ha,Matrix.mul_assoc x P (P*xᴴ),← Matrix.mul_assoc P P,hi]
  have hy : (x * P) * xᴴ = (x * P) * (x * P)ᴴ := by
    rw [← hx,conjTranspose_mul,ha,Matrix.mul_assoc]
  have ht := congrArg RCLike.re (GrowthAlignment.unitRowTrace (x + x * P))
  rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    hx,hy,trace_add,trace_add,trace_add] at ht
  simp only [GrowthAlignment.unitRowTrace,map_add,RCLike.ofReal_re] at ht
  change ‖x + x * P‖^2 = ‖x‖^2 + 3 * ‖x * P‖^2
  linarith

theorem Orthogonal.change_bound {F : Matrix I A 𝕜} {U : Matrix A I 𝕜}
    (hf : Orthogonal F U) {p : ℝ} (hp : 0 ≤ p) (x : Row 𝕜 I)
    (hx : ‖x * F * U‖^2 ≤ p * ‖x‖^2) (b : Bool) :
    ‖change b x (x * F * U)‖ ≤ Real.sqrt (1 + 3*p) * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  cases b
  · have hm := pow_le_pow_left₀ (norm_nonneg _) (hf.contraction x).2 2
    simpa [change] using hm.trans (show ‖x‖^2 ≤ (1+3*p)*‖x‖^2 from
      le_mul_of_one_le_left (sq_nonneg _) (by linarith))
  · simp only [change,ite_true,hf.plus]
    linarith

abbrev Batch (τ ρ : Type*) := τ ⊕ τ ⊕ τ ⊕ τ ⊕ ρ

theorem batch_count (τ ρ : Type*) [Fintype τ] [Fintype ρ] :
    Fintype.card (Batch τ ρ) = 4 * Fintype.card τ + Fintype.card ρ := by
  simp only [Batch,Fintype.card_sum]
  omega

variable {F : Matrix I A 𝕜} {G : Matrix J B 𝕜} {H : Matrix K C 𝕜}
    {U : Matrix A I 𝕜} {V : Matrix B J 𝕜} {W : Matrix C K 𝕜}

def mix (u v : Atom 𝕜 I J K) (i j k : Bool) : Atom 𝕜 I J K :=
  weight ((4:𝕜)⁻¹) ⟨change i u.x v.x,change j u.y v.y,change k u.z v.z⟩

omit [Fintype I] [Fintype J] [Fintype K] in
theorem four (u v : Atom 𝕜 I J K) :
    tensor (mix u v false false false) + (tensor (mix u v false true true) +
    (tensor (mix u v true false true) + (tensor (mix u v true true false) +
      tensor v))) = tensor u := by
  ext ⟨⟨⟩,⟨⟩,⟨⟩⟩ ⟨i,j,k⟩ : 1
  simp [tensor,mix,change,weight]
  ring

def batch (F : Matrix I A 𝕜) (G : Matrix J B 𝕜) (H : Matrix K C 𝕜)
    (U : Matrix A I 𝕜) (V : Matrix B J 𝕜) (W : Matrix C K 𝕜)
    (u : τ → Atom 𝕜 I J K) (v : ρ → Atom 𝕜 A B C) :
    Batch τ ρ → Atom 𝕜 I J K :=
  let q := push U V W ∘ (push F G H ∘ u)
  Sum.elim (fun t => mix (u t) (q t) false false false)
    (Sum.elim (fun t => mix (u t) (q t) false true true)
    (Sum.elim (fun t => mix (u t) (q t) true false true)
    (Sum.elim (fun t => mix (u t) (q t) true true false) (push U V W ∘ v))))

variable (u : τ → Atom 𝕜 I J K) (v : ρ → Atom 𝕜 A B C)

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem batch_value (U : Matrix A I 𝕜) (V : Matrix B J 𝕜) (W : Matrix C K 𝕜)
    (he : value (push F G H ∘ u) = value v) :
    value (batch F G H U V W u v) = value u := by
  have hc : value (push U V W ∘ v) = value (push U V W ∘ (push F G H ∘ u)) := by
    rw [value_push,value_push,he]
  change (∑ t, tensor (batch F G H U V W u v t)) = _
  simp only [Batch,Fintype.sum_sum_type,batch,Sum.elim_inl,Sum.elim_inr]
  unfold value at hc
  rw [hc,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun t _ => four _ _

theorem batch_post (hf : U * F = 1) (hg : V * G = 1) (hh : W * H = 1) :
    growth (push F G H ∘ batch F G H U V W u v) = growth v := by
  simp only [growth,Batch,Fintype.sum_sum_type,batch,Function.comp_apply,Sum.elim_inl,
    Sum.elim_inr,push_lift F G H U V W hf hg hh]
  simp [mass,push,mix,weight,change,Matrix.smul_mul,Matrix.sub_mul,Matrix.mul_assoc,hf,hg,hh]

theorem batch_pre (hf : Orthogonal F U) (hg : Orthogonal G V)
    (hh : Orthogonal H W) {p : ℝ} (hp : 0 ≤ p)
    (hx : ∀ t, ‖(u t).x * F * U‖^2 ≤ p * ‖(u t).x‖^2)
    (hy : ∀ t, ‖(u t).y * G * V‖^2 ≤ p * ‖(u t).y‖^2)
    (hz : ∀ t, ‖(u t).z * H * W‖^2 ≤ p * ‖(u t).z‖^2) :
    growth (batch F G H U V W u v) ≤
      Real.sqrt (1+3*p)^3 * growth u + growth (push U V W ∘ v) := by
  let q := push U V W ∘ (push F G H ∘ u)
  have he (t : τ) (i j k : Bool) :
      mass (mix (u t) (q t) i j k) ≤ (Real.sqrt (1+3*p)^3 * mass (u t))/4 := by
    have hw : ‖(4:𝕜)⁻¹‖ = (4:ℝ)⁻¹ := by norm_num
    simp only [mix,weight,mass,norm_smul,hw,q,Function.comp_apply,push]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (hf.change_bound hp _ (hx t) i)
      (by norm_num)) (mul_le_mul (hg.change_bound hp _ (hy t) j)
        (hh.change_bound hp _ (hz t) k) (norm_nonneg _) (by positivity))
      (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  simp only [growth,Batch,Fintype.sum_sum_type,batch,Sum.elim_inl,Sum.elim_inr]
  rw [← add_assoc,← add_assoc,← add_assoc,← sum_add_distrib,← sum_add_distrib,
    ← sum_add_distrib,Finset.mul_sum]
  apply add_le_add_left
  apply sum_le_sum
  intro t _
  exact (add_le_add (add_le_add (add_le_add (he t false false false)
    (he t false true true)) (he t true false true)) (he t true true false)).trans
      (le_of_eq (by ring))

/-- Uniform projection cap on the coordinate rows. -/
def RowCap [DecidableEq I] (F : Matrix I A 𝕜) (d p : ℝ) : Prop :=
  ∀ i, (d * ‖basis (𝕜 := 𝕜) i * F‖)^2 ≤ p

theorem RowCap.weighted [DecidableEq I] {d p : ℝ} (hx : RowCap F d p)
    (hd : 0 ≤ d) (hu : U * Uᴴ = ((d^2:ℝ) : 𝕜) • (1 : Matrix A A 𝕜)) (i : I) (b : 𝕜) :
    ‖(b • basis i) * F * U‖^2 ≤ p * ‖b • basis (𝕜 := 𝕜) i‖^2 := by
  rw [Matrix.smul_mul,Matrix.smul_mul,norm_smul,norm_smul,lift_length hd hu,
    basis_unit,mul_one,mul_pow,mul_comm (‖b‖^2)]
  exact mul_le_mul_of_nonneg_right (hx i) (sq_nonneg _)

variable {σ ι : Type*} [Fintype σ] [Fintype ι]
  [DecidableEq σ] [DecidableEq ι] [DecidableEq τ]

def signLabel : Batch (τ × σ) (σ × ι) → σ :=
  Sum.elim Prod.snd (Sum.elim Prod.snd (Sum.elim Prod.snd (Sum.elim Prod.snd Prod.fst)))

/-- The four-sign plan, uniform in every list of input coefficients.
In the flat Fourier case p=M/L, d*e*f=1/√L and m=M. -/
theorem signed_plan (x : τ → Row 𝕜 σ) (Y Z : τ → σ → Row 𝕜 (σ × ι))
    (h : Full x Y Z) {d e f p : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : 0 ≤ f) (hp : 0 ≤ p)
    (hx : ((d^2:ℝ) : 𝕜) • ((firstMap x)ᴴ * firstMap x) = 1)
    (hy : ((e^2:ℝ) : 𝕜) • ((otherMap Y)ᴴ * otherMap Y) = 1)
    (hz : ((f^2:ℝ) : 𝕜) • ((otherMap Z)ᴴ * otherMap Z) = 1)
    (cx : RowCap (firstMap x) d p) (cy : RowCap (otherMap Y) e p)
    (cz : RowCap (otherMap Z) f p) :
    ∃ plan : Batch (τ × σ) (σ × ι) → Atom 𝕜 τ (τ × σ) (τ × σ),
      ∀ a : σ → 𝕜,
        let u := fun t => weight (a (signLabel t)) (plan t)
        value u = value (source a) ∧
        growth (push (firstMap x) (otherMap Y) (otherMap Z) ∘ u) =
          Fintype.card ι * ∑ h, ‖a h‖ ∧
        growth u ≤ (Real.sqrt (1 + 3*p)^3 * (Fintype.card τ : ℝ) +
          d*e*f * Fintype.card ι) * ∑ h, ‖a h‖ := by
  obtain ⟨U,hu,hU⟩ := adjoint_section hx
  obtain ⟨V,hv,hV⟩ := adjoint_section hy
  obtain ⟨W,hw,hW⟩ := adjoint_section hz
  let D (a : σ → 𝕜) := batch (firstMap x) (otherMap Y) (otherMap Z) U V W
    (source a) (target a)
  refine ⟨D (fun _ => 1),?_⟩
  intro a u
  have eq : u = D a := by
    funext t
    rcases t with t|t|t|t|t <;>
      simp [u,D,batch,signLabel,weight,source,target,mix,change,push,smul_sub,smul_add,
        Matrix.smul_mul,smul_smul,mul_comm]
  rw [eq]
  unfold D
  refine ⟨batch_value _ _ U V W (realizes x Y Z h a), ?_, ?_⟩
  · rw [batch_post _ _ hu.section_eq hv.section_eq hw.section_eq,growth_target]
  · have hy' (t : τ × σ) : ‖basis t * otherMap Y * V‖^2 ≤
        p * ‖basis (𝕜 := 𝕜) t‖^2 := by simpa using cy.weighted he hV t 1
    have hz' (t : τ × σ) : ‖basis t * otherMap Z * W‖^2 ≤
        p * ‖basis (𝕜 := 𝕜) t‖^2 := by simpa using cz.weighted hf hW t 1
    apply (batch_pre (source a) (target a) hu hv hw hp
      (fun t => cx.weighted hd hU t.1 (a t.2)) hy' hz').trans
    rw [growth_source,lift_growth hd he hf hU hV hW,growth_target]
    exact le_of_eq (by ring)

#print axioms batch_count
#print axioms batch_value
#print axioms batch_post
#print axioms batch_pre
#print axioms signed_plan
end
end GrowthShared
