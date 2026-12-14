import GrowthMixedTrace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-! Removing one nonzero eigenvalue of a product by orthogonal output
projections on all three factors. The intermediate spaces stay fixed. -/
namespace GrowthEigen
open Matrix GrowthAlignment Polynomial
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "V" => Matrix ι Unit ℂ

def nz (D : M) := D.charpoly.roots.filter (· ≠ 0)

omit [DecidableEq ι] in
theorem unit (x : V) (hx : ‖x‖ = 1) : xᴴ*x = 1 := by
  have ht := unitRowTrace xᴴ
  rw [conjTranspose_conjTranspose, frobenius_norm_conjTranspose, hx,one_pow,RCLike.ofReal_one] at ht
  ext i j
  cases i; cases j
  rw [Matrix.one_apply_eq]
  simpa only [Matrix.trace,Fintype.sum_unique,Matrix.diag_apply] using ht

theorem unit_eigen (D : M) (z : ℂ) (hz : z ∈ nz D) :
    ∃ x : V, ‖x‖ = 1 ∧ D*x = z • x := by
  have he : Module.End.HasEigenvalue D.mulVecLin z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_mulVecLin]
    exact (mem_roots D.charpoly_monic.ne_zero).mp (Multiset.mem_filter.mp hz).1
  obtain ⟨v,hv⟩ := he.exists_hasEigenvector
  let y : V := Matrix.of fun i _ => v i
  have hy : y ≠ 0 := by
    intro hy
    apply hv.2
    funext i
    exact congrArg (fun w : V => w i ()) hy
  have h : D*y = z • y := by
    ext i j
    exact congrFun hv.apply_eq_smul i
  have hp := norm_pos_iff.mpr hy
  refine ⟨(‖y‖ : ℂ)⁻¹ • y,?_,?_⟩
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,inv_mul_cancel₀ hp.ne']
  · rw [Matrix.mul_smul,h,smul_comm]

/-- Splitting off an eigenline without changing the matrix dimension. -/
theorem factor (F G : M) (h : F*G = 0) :
    F.charpoly * G.charpoly = X^(Fintype.card ι) * (F+G).charpoly := by
  have he : F.charmatrix * G.charmatrix = (X : ℂ[X]) • (F+G).charmatrix := by
    simp only [Matrix.charmatrix,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,← map_mul,h,map_zero,map_add,smul_sub,smul_add]
    abel
  rw [Matrix.charpoly,Matrix.charpoly,← Matrix.det_mul,he,Matrix.det_smul,Matrix.charpoly]

theorem root_drop (D : M) (x : V) (z : ℂ) (hz : z ≠ 0)
    (hx : ‖x‖ = 1) (he : D*x = z • x) :
    nz D = {z} + nz ((1-x*xᴴ)*D) := by
  let F := D*(1-x*xᴴ)
  let G := (z • x)*xᴴ
  have h : F*G = 0 := by
    unfold F G
    rw [← Matrix.mul_assoc,Matrix.mul_smul,
      Matrix.mul_assoc D, Matrix.sub_mul,Matrix.one_mul, Matrix.mul_assoc x,unit x hx,
      Matrix.mul_one,sub_self, Matrix.mul_zero,smul_zero,Matrix.zero_mul]
  have hs : F+G = D := by
    unfold F G
    rw [Matrix.mul_sub,Matrix.mul_one,
      ← Matrix.mul_assoc,he,sub_add_cancel]
  have hg : (X : ℂ[X]) * G.charpoly = X^(Fintype.card ι) * (X-C z) := by
    have hw := Matrix.charpoly_mul_comm' (z • x) xᴴ
    rw [Fintype.card_unit,pow_one,Matrix.mul_smul,unit x hx,Matrix.smul_one_eq_diagonal,
      Matrix.charpoly_diagonal,Fintype.prod_unique] at hw
    exact hw
  have hp : F.charpoly * (X-C z) = X * D.charpoly := by
    apply mul_left_cancel₀ (pow_ne_zero (Fintype.card ι) (X_ne_zero (R:=ℂ)))
    rw [mul_left_comm,hg.symm,mul_left_comm, factor F G h,hs,mul_left_comm]
  have hr := congrArg Polynomial.roots hp
  rw [roots_mul (mul_ne_zero F.charpoly_monic.ne_zero (X_sub_C_ne_zero z)),
    roots_mul (mul_ne_zero X_ne_zero D.charpoly_monic.ne_zero),roots_X_sub_C,roots_X] at hr
  unfold nz
  rw [Matrix.charpoly_mul_comm]
  change _ = _ + F.charpoly.roots.filter _
  simpa [Multiset.filter_singleton, Multiset.filter_add,hz,add_comm] using
    (congrArg (fun s : Multiset ℂ => s.filter (· ≠ 0)) hr.symm)

theorem trace_drop (D : M) (x : V) (z : ℂ)
    (hx : ‖x‖ = 1) (he : D*x = z • x) :
    (D*D).trace = z^2 + (((1-x*xᴴ)*D)*((1-x*xᴴ)*D)).trace := by
  let P := x*xᴴ
  have hp : D*P = z • P := by unfold P; rw [← Matrix.mul_assoc,he,Matrix.smul_mul]
  have hi : P*P = P := by
    unfold P
    rw [Matrix.mul_assoc,← Matrix.mul_assoc xᴴ,unit x hx,Matrix.one_mul]
  have ht : P.trace = 1 := by unfold P; rw [trace_mul_comm,unit x hx]; simp
  change _ = _ + (((1-P)*D)*((1-P)*D)).trace
  have hu : (P*D).trace = z := by rw [trace_mul_comm,hp,trace_smul,ht,smul_eq_mul,mul_one]
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul _ _ (D-P*D)]
  simp only [Matrix.mul_sub,← Matrix.mul_assoc,hp, Matrix.smul_mul,trace_sub,trace_smul,
    hu,smul_eq_mul]
  rw [trace_mul_comm (P*D) D,← Matrix.mul_assoc,hp,Matrix.smul_mul,trace_smul,hu,
    smul_eq_mul,Matrix.mul_assoc P D P,hp,Matrix.mul_smul,hi,Matrix.smul_mul,trace_smul,
    hu,smul_eq_mul]
  ring

theorem trace_zero (D : M) (h : nz D = 0) : D.trace = 0 := by
  rw [trace_eq_sum_roots_charpoly]
  refine Multiset.sum_eq_zero fun z hz => ?_
  by_contra hn
  have hr : z ∈ nz D := Multiset.mem_filter.mpr ⟨hz,hn⟩
  simp [h] at hr

theorem trace_square_zero (D : M) (h : nz D = 0) : (D*D).trace = 0 := by
  rw [← pow_two,trace_eq_sum_roots_charpoly]
  refine Multiset.sum_eq_zero fun z hz => ?_
  have hr := mem_spectrum_of_isRoot_charpoly
    ((mem_roots (D^2).charpoly_monic.ne_zero).mp hz)
  rw [spectrum.map_pow_of_pos D (by decide : 0 < 2)] at hr
  obtain ⟨w,hw,rfl⟩ := hr
  have hw0 : w = 0 := by
    by_contra hn
    have hm : w ∈ nz D := Multiset.mem_filter.mpr ⟨(mem_roots D.charpoly_monic.ne_zero).mpr
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hw),hn⟩
    simp [h] at hm
  simp [hw0]

omit [DecidableEq ι] in
theorem normalize (x : V) (hx : x ≠ 0) : ∃ y : V, ∃ a : ℂ, ‖y‖ = 1 ∧ a ≠ 0 ∧ x = a • y := by
  have hp := norm_pos_iff.mpr hx
  have hn := (Complex.ofReal_ne_zero.mpr hp.ne')
  refine ⟨(‖x‖ : ℂ)⁻¹ • x,‖x‖,?_,hn,(smul_inv_smul₀ hn x).symm⟩
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,inv_mul_cancel₀ hp.ne']

omit [DecidableEq ι] in
theorem directions (A B C : M) (x : V) (z : ℂ) (hx : ‖x‖ = 1) (hz : z ≠ 0)
    (he : A*B*C*x = z • x) :
    ∃ (y w : V) (a b c : ℂ), ‖y‖ = 1 ∧ ‖w‖ = 1 ∧
      A*w = a • x ∧ B*y = b • w ∧ C*x = c • y ∧ a*b*c = z := by
  have hn : z • x ≠ 0 := smul_ne_zero hz (norm_ne_zero_iff.mp (by rw [hx]; norm_num))
  rw [Matrix.mul_assoc (A*B)] at he
  have hc : C*x ≠ 0 := by
    intro h
    rw [h,Matrix.mul_zero] at he
    exact hn he.symm
  obtain ⟨y,c,hy,hc',hcy⟩ := normalize (C*x) hc
  rw [hcy,Matrix.mul_smul,Matrix.mul_assoc] at he
  have hb : B*y ≠ 0 := by
    intro h
    rw [h,Matrix.mul_zero,smul_zero] at he
    exact hn he.symm
  obtain ⟨w,b,hw,hb',hbw⟩ := normalize (B*y) hb
  rw [hbw,Matrix.mul_smul,smul_smul] at he
  refine ⟨y,w,(c*b)⁻¹*z,b,c,hy,hw,?_,hbw,hcy,?_⟩
  · rw [← smul_smul,← he,inv_smul_smul₀ (mul_ne_zero hc' hb')]
  · field_simp

theorem loss (A : M) (x y : V) (a : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : A*y = a • x) :
    ‖a‖^2 + ‖(1-x*xᴴ)*A‖^2 ≤ ‖A‖^2 := by
  have h := residual A xᴴ (by rw [frobenius_norm_conjTranspose,hx])
  rw [conjTranspose_conjTranspose] at h
  have hu := Matrix.frobenius_norm_mul (xᴴ*A) y
  have ho : ‖(1 : Matrix Unit Unit ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
    simp [rowSquare]
  rw [Matrix.mul_assoc,he,Matrix.mul_smul,unit x hx,norm_smul,ho,mul_one,hy,mul_one] at hu
  rw [Matrix.sub_mul,Matrix.one_mul,h]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2]

theorem vanish (A : M) (x y : V) (a : ℂ) (hx : ‖x‖ = 1)
    (he : A*y = a • x) :
    (1-x*xᴴ)*A*y = 0 := by
  rw [Matrix.mul_assoc,he,Matrix.mul_smul,Matrix.sub_mul,Matrix.one_mul, Matrix.mul_assoc x,
    unit x hx,Matrix.mul_one,sub_self,smul_zero]

theorem compress (A B C : M) (x y w : V) (a b : ℂ) (hx : ‖x‖ = 1) (hw : ‖w‖ = 1)
    (ha : A*w = a • x) (hb : B*y = b • w) :
    ((1-x*xᴴ)*A) * ((1-w*wᴴ)*B) * ((1-y*yᴴ)*C) = (1-x*xᴴ)*(A*B*C) := by
  have hu : (1-x*xᴴ)*A*(1-w*wᴴ) = (1-x*xᴴ)*A := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,vanish A x w a hx ha,
      Matrix.zero_mul,sub_zero]
  have hv : (1-w*wᴴ)*B*(1-y*yᴴ) = (1-w*wᴴ)*B := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,vanish B w y b hw hb,
      Matrix.zero_mul,sub_zero]
  rw [Matrix.mul_assoc ((1-x*xᴴ)*A),← Matrix.mul_assoc ((1-w*wᴴ)*B),hv,
    ← Matrix.mul_assoc,← Matrix.mul_assoc ((1-x*xᴴ)*A),hu, Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc A]


theorem peel (A B C : M) (z : ℂ) (hz : z ∈ nz (A*B*C)) :
    ∃ (F G H : M) (a b c : ℂ), nz (A*B*C) = {z} + nz (F*G*H) ∧
      ((A*B*C)*(A*B*C)).trace = z^2 + ((F*G*H)*(F*G*H)).trace ∧
      ‖a‖^2 + ‖F‖^2 ≤ ‖A‖^2 ∧ ‖b‖^2 + ‖G‖^2 ≤ ‖B‖^2 ∧ ‖c‖^2 + ‖H‖^2 ≤ ‖C‖^2 ∧ a*b*c=z := by
  obtain ⟨x,hx,he⟩ := unit_eigen _ _ hz
  have hn := (Multiset.mem_filter.mp hz).2
  obtain ⟨y,w,a,b,c,hy,hw,ha,hb,hc,habc⟩ := directions A B C x z hx hn he
  refine ⟨(1-x*xᴴ)*A,(1-w*wᴴ)*B,(1-y*yᴴ)*C,a,b,c,?_,?_,
    loss A x w a hx hw ha,loss B w y b hw hy hb,loss C y x c hy hx hc,habc⟩
  · rw [compress A B C x y w a b hx hw ha hb,← root_drop _ _ z hn hx he]
  · rw [compress A B C x y w a b hx hw ha hb,← trace_drop _ _ z hx he]

#print axioms peel
end
end GrowthEigen
