import GrowthSharedUniversal

/-! Source growth for an orthogonally lifted recomposition. -/
namespace GrowthShared
open Matrix Finset GrowthGadget
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 I J K A B C τ ρ : Type*} [RCLike 𝕜]
  [Fintype I] [Fintype J] [Fintype K] [Fintype A] [Fintype B] [Fintype C]
  [Fintype τ] [Fintype ρ] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Row multiplication by F, followed by a section U. -/
structure Orthogonal (F : Matrix I A 𝕜) (U : Matrix A I 𝕜) : Prop where
  section_eq : U * F = 1
  hermitian : (F * U)ᴴ = F * U

variable {F : Matrix I A 𝕜} {G : Matrix J B 𝕜} {H : Matrix K C 𝕜}
    {U : Matrix A I 𝕜} {V : Matrix B J 𝕜} {W : Matrix C K 𝕜}

theorem Orthogonal.idempotent (hf : Orthogonal F U) :
    F * U * (F * U) = F * U := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc U,hf.section_eq,Matrix.one_mul]

theorem Orthogonal.contraction (hf : Orthogonal F U) (x : Row 𝕜 I) :
    ‖x * F * U‖ ≤ ‖x‖ ∧ ‖x - x * F * U‖ ≤ ‖x‖ := by
  classical
  have ha := hf.hermitian
  have hi := hf.idempotent
  rw [Matrix.mul_assoc]
  constructor
  · have h := GrowthFrame.proj_contract _ ha hi xᴴ
    rw [← ha, ← conjTranspose_mul, frobenius_norm_conjTranspose,
      frobenius_norm_conjTranspose] at h
    exact le_of_sq_le_sq h (norm_nonneg _)
  · let Q := 1 - F * U
    have qa : Qᴴ = Q := by simp [Q,ha]
    have qi : Q*Q = Q := by
      unfold Q
      rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hi,sub_self,sub_zero]
    have h := GrowthFrame.proj_contract Q qa qi xᴴ
    rw [← qa, ← conjTranspose_mul, frobenius_norm_conjTranspose,
      frobenius_norm_conjTranspose] at h
    rw [show Q = 1 - F * U from rfl,Matrix.mul_sub,Matrix.mul_one] at h
    exact le_of_sq_le_sq h (norm_nonneg _)

/-- The sum of projected coordinate lengths only needs the dimension
of the target, with no row-by-row incoherence assumption. -/
theorem Orthogonal.row_bound [DecidableEq I] (hf : Orthogonal F U) :
    ∑ i, ‖basis (𝕜 := 𝕜) i * F * U‖ ≤
      Real.sqrt ((Fintype.card I : ℝ) * Fintype.card A) := by
  have he : ∑ i, ‖basis (𝕜 := 𝕜) i * F * U‖^2 = (Fintype.card A : ℝ) := by
    calc
      _ = ‖F*U‖^2 := by
        simp only [Matrix.mul_assoc, GrowthAlignment.rowSquare, Fintype.sum_unique,
          show (default : Unit) = () from rfl,basis_mul]
      _ = RCLike.re (F*U).trace :=
        GrowthSpan.projection_norm_sq _ hf.hermitian hf.idempotent
      _ = _ := by rw [trace_mul_comm, hf.section_eq, trace_one, RCLike.natCast_re]
  apply Real.le_sqrt_of_sq_le
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ))
    (fun i => ‖basis (𝕜 := 𝕜) i * F * U‖)
  simpa only [one_mul, one_pow, sum_const, card_univ,nsmul_eq_mul,mul_one,he] using h

/-- Only the two later discarded groups see the first projection.
Consequently the excess depends on its projected norm. -/
theorem three_cost (hf : Orthogonal F U) (hg : Orthogonal G V) (hh : Orthogonal H W)
    (u : Atom 𝕜 I J K) :
    mass (first F U u) + (mass (second F G U V u) + mass (third F G H U V W u)) ≤
      mass u + 2 * (‖u.x * F * U‖ * (‖u.y‖ * ‖u.z‖)) := by
  obtain ⟨_,hx⟩ := hf.contraction u.x
  obtain ⟨hy,hy'⟩ := hg.contraction u.y
  obtain ⟨_,hz⟩ := hh.contraction u.z
  rw [two_mul]
  simp only [first,second,third,mass]
  gcongr

theorem growth_pre (hf : Orthogonal F U) (hg : Orthogonal G V) (hh : Orthogonal H W)
    (u : τ → Atom 𝕜 I J K) (v : ρ → Atom 𝕜 A B C) :
    growth (rebuild F G H U V W u v) ≤
      growth u + 2 * (∑ t, ‖(u t).x * F * U‖ * (‖(u t).y‖ * ‖(u t).z‖)) +
      growth (push U V W ∘ v) := by
  have h := sum_le_sum (s := univ) (fun t _ => three_cost hf hg hh (u t))
  simp only [growth,Copies,Fintype.sum_sum_type,rebuild,Function.comp_apply,Sum.elim_inl,
    Sum.elim_inr, sum_add_distrib,← Finset.mul_sum] at h ⊢
  rw [← add_assoc _ _ (∑ _ : ρ, _), ← add_assoc]
  exact add_le_add_left h _

/-- The factor on lifted target rows when the adjoint columns have
a common scale. This follows for the Fourier maps by orthogonality. -/
theorem lift_length {d : ℝ} (hd : 0 ≤ d)
    (he : U * Uᴴ = ((d^2:ℝ) : 𝕜) • (1 : Matrix A A 𝕜)) (x : Row 𝕜 A) :
    ‖x * U‖ = d * ‖x‖ := by
  have h := congrArg RCLike.re (GrowthAlignment.unitRowTrace (x * U))
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U,he,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,GrowthAlignment.unitRowTrace,
    RCLike.re_ofReal_mul,RCLike.ofReal_re,RCLike.ofReal_re] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,h]

theorem lift_growth {d e f : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hu : U * Uᴴ = ((d^2:ℝ) : 𝕜) • (1 : Matrix A A 𝕜))
    (hv : V * Vᴴ = ((e^2:ℝ) : 𝕜) • (1 : Matrix B B 𝕜))
    (hw : W * Wᴴ = ((f^2:ℝ) : 𝕜) • (1 : Matrix C C 𝕜))
    (v : ρ → Atom 𝕜 A B C) :
    growth (push U V W ∘ v) = d*e*f * growth v := by
  rw [growth,growth,Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [Function.comp_apply,push,mass,lift_length hd hu,lift_length he hv,lift_length hf hw]
  ring

/-- For a scaled coisometry the adjoint, rescaled, has both properties
needed for the simultaneous estimate. -/
theorem adjoint_section {d : ℝ} (h : ((d^2:ℝ) : 𝕜) • (Fᴴ * F) = 1) :
    ∃ U, Orthogonal F U ∧ U * Uᴴ = ((d^2:ℝ) : 𝕜) • (1 : Matrix A A 𝕜) := by
  let c := ((d^2:ℝ) : 𝕜)
  have hc : star c = c := by simp [c, RCLike.star_def]
  refine ⟨c • Fᴴ,⟨?_,?_⟩,?_⟩
  · rw [Matrix.smul_mul]
    exact h
  · rw [Matrix.mul_smul,conjTranspose_smul,hc,conjTranspose_mul,conjTranspose_conjTranspose]
  · rw [conjTranspose_smul,hc,conjTranspose_conjTranspose,Matrix.mul_smul,
      Matrix.smul_mul,show c • (Fᴴ*F) = 1 from h]

variable {σ ι : Type*} [Fintype σ] [Fintype ι]
  [DecidableEq σ] [DecidableEq ι] [DecidableEq τ]

/-- Joint bounds before and after the same full substitution.
Here d,e,f are the norm factors for the three sections. -/
theorem balanced (x : τ → Row 𝕜 σ) (Y Z : τ → σ → Row 𝕜 (σ × ι))
    (h : Full x Y Z) {d e f : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hx : ((d^2:ℝ) : 𝕜) • ((firstMap x)ᴴ * firstMap x) = 1)
    (hy : ((e^2:ℝ) : 𝕜) • ((otherMap Y)ᴴ * otherMap Y) = 1)
    (hz : ((f^2:ℝ) : 𝕜) • ((otherMap Z)ᴴ * otherMap Z) = 1) :
    ∃ plan : Copies (τ × σ) (σ × ι) → Atom 𝕜 τ (τ × σ) (τ × σ),
      ∀ a : σ → 𝕜,
        let u := fun p => weight (a (label p)) (plan p)
        value u = value (source a) ∧
        growth (push (firstMap x) (otherMap Y) (otherMap Z) ∘ u) =
          Fintype.card ι * ∑ h, ‖a h‖ ∧
        growth u ≤ ((Fintype.card τ : ℝ) +
          2 * Real.sqrt ((Fintype.card τ : ℝ) * Fintype.card σ) +
          d*e*f * Fintype.card ι) * ∑ h, ‖a h‖ := by
  obtain ⟨U,hu,hU⟩ := adjoint_section hx
  obtain ⟨V,hv,hV⟩ := adjoint_section hy
  obtain ⟨W,hw,hW⟩ := adjoint_section hz
  let D (a : σ → 𝕜) := rebuild (firstMap x) (otherMap Y) (otherMap Z) U V W
    (source a) (target a)
  refine ⟨D (fun _ => 1),?_⟩
  intro a u
  have eq : u = D a := by
    funext p
    rcases p with p|p|p|p <;>
      simp [u,D,rebuild,label,weight,source,target,first,second,third,push,smul_sub,
        Matrix.smul_mul]
  rw [eq]
  unfold D
  refine ⟨value_rebuild _ _ _ _ _ _ _ _ (realizes x Y Z h a), ?_, ?_⟩
  · rw [growth_rebuild _ _ _ _ _ _ _ _ hu.section_eq hv.section_eq hw.section_eq, growth_target]
  · apply (growth_pre hu hv hw (source a) (target a)).trans
    rw [growth_source,lift_growth hd he hf hU hV hW,growth_target]
    have hs : ∑ p : τ × σ,
        ‖(source a p).x * firstMap x * U‖ * (‖(source a p).y‖ * ‖(source a p).z‖) =
        (∑ r, ‖basis (𝕜 := 𝕜) r * firstMap x * U‖) * ∑ h, ‖a h‖ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro k _
      simp [source,basis_unit,Matrix.smul_mul,norm_smul,mul_comm]
    rw [hs,add_mul,add_mul,mul_assoc (2:ℝ),mul_assoc (d*e*f)]
    gcongr
    exact hu.row_bound

#print axioms Orthogonal.row_bound
#print axioms growth_pre
#print axioms lift_growth
#print axioms adjoint_section
#print axioms balanced
end
end GrowthShared
