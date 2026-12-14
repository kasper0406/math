import SmithBiasedDiag

/-! Singular low slice with the high row fixed. -/
namespace SmithMixed.Flag.Joint.Biased
open Price Matrix Finset Bridge
noncomputable section

open Branch Rank
variable {K E I : Type} [Field K] [Fintype E]
    {t : Chart E (fun _ : Arm => Bit)} {c : I → E → K}
    {p : Arm → Law Bit}
variable {F J : Type} [Fintype F] [Fintype I] {B : Arm → Type}
    [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}

open Polynomial

theorem singular_low [IsAlgClosed K] (A D : Mat K) (h : D.det ≠ 0) :
    ∃ x : K,(A + x • D).det = 0 := by
  let c := A 0 0 * D 1 1 + D 0 0 * A 1 1 - A 0 1 * D 1 0 - D 0 1 * A 1 0
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (C D.det * X^2 + C c * X + C A.det)
    (by rw [degree_quadratic h]; decide)
  refine ⟨x,?_⟩
  simp only [Polynomial.IsRoot,eval_add,eval_mul,eval_C,eval_pow,eval_X,c,det_fin_two] at hx
  simp [det_fin_two]
  linear_combination hx

theorem trim (A D : Mat K) (ha : A.det = 0) :
    ∃ U V : Mat K,U.det ≠ 0 ∧ V.det ≠ 0 ∧
      (∀ i j, (U*A*Vᵀ) i j ≠ 0 → i = 0 ∧ j = 0) ∧
      ((U*D*Vᵀ) 1 1 = 0 ∨ ((U*D*Vᵀ) 0 1 = 0 ∧ (U*D*Vᵀ) 1 0 = 0)) := by
  obtain ⟨U,V,hu,hv,hl⟩ := concentrate A ha
  let M := U * D * Vᵀ
  let N := U * A * Vᵀ
  by_cases hm : M 1 1 = 0
  · exact ⟨U,V,hu,hv,hl,Or.inl hm⟩
  let R : Mat K := !![M 1 1,-M 0 1;0,1]
  let S : Mat K := !![M 1 1,-M 1 0;0,1]
  have hr : R.det ≠ 0 := by simpa [R,det_fin_two] using hm
  have hs : S.det ≠ 0 := by simpa [S,det_fin_two] using hm
  have he (B : Mat K) : R*U*B*(S*V)ᵀ = R*(U*B*Vᵀ)*Sᵀ := by simp [Matrix.mul_assoc]
  refine ⟨R*U,S*V,by rw [det_mul]; exact mul_ne_zero hr hu,
    by rw [det_mul]; exact mul_ne_zero hs hv,?_,Or.inr ?_⟩
  · rw [he]
    have hn (i j : Bit) (h : ¬(i = 0 ∧ j = 0)) : N i j = 0 := by_contra (fun he => h (hl _ _ he))
    intro i j
    change (R*N*Sᵀ) i j ≠ 0 → _
    fin_cases i <;> fin_cases j <;> simp [R,S,Matrix.mul_apply,Matrix.vecMul,dotProduct,Bit,Fin.sum_univ_succ,
      hn 1 1 (by decide),hn 0 1 (by decide),hn 1 0 (by decide)]
  rw [he]
  change (R*M*Sᵀ) 0 1 = 0 ∧ (R*M*Sᵀ) 1 0 = 0
  simp [R,S,Matrix.mul_apply,Matrix.vecMul,dotProduct,Bit,Fin.sum_univ_succ]
  all_goals first | ring1 | constructor <;> ring

set_option maxHeartbeats 600000 in
theorem normal [IsAlgClosed K] (hp : Skew p) (a : E → K) (hd : (row t a 1).det ≠ 0)
    (hr : Rich t a 0) :
    ∃ G : Arm → Mat K, (∀ l, Adapted (p l) (G l)) ∧ Thin (act t a G) ∧
      act t a G ![0,0,0] ≠ 0 ∧
      ((act t a G ![1,1,1] = 0 ∧ act t a G ![1,1,0] ≠ 0 ∧ act t a G ![1,0,1] ≠ 0) ∨
      ((∀ i,act t a G ![1,i,i] ≠ 0) ∧ ∀ x,act t a G x ≠ 0 → x 1 = x 2)) := by
  obtain ⟨x,hx⟩ := singular_low (row t a 0) (row t a 1) hd
  obtain ⟨U,V,hu,hv,hl,hh⟩ := trim _ (row t a 1) hx
  let G : Arm → Mat K := ![!![1,x;0,1],U,V]
  have hg (l) : (G l).det ≠ 0 := by
    fin_cases l
    · simp [G,det_fin_two]
    · exact hu
    exact hv
  have hthin : Thin (act t a G) := by
    intro z hz h0
    rw [formula,h0] at hz
    exact hl _ _ (by simpa [G] using hz)
  let M := U * row t a 1 * Vᵀ
  have high (i j : Bit) : act t a G ![1,i,j] = M i j := by rw [formula]; simp [G,M]
  have hn : M.det ≠ 0 := by simp only [M,det_mul,det_transpose]; exact mul_ne_zero (mul_ne_zero hu hd) hv
  rw [det_fin_two] at hn
  refine ⟨G,hp.adapt _ hg rfl,hthin,?_,?_⟩
  · obtain ⟨z,hz,he⟩ := hr G hg 0
    rw [show (![0,0,0] : Label) = corner 0 from Branch.eta (corner 0),← same hz (hthin _ he hz).1 (hthin _ he hz).2]; exact he
  rcases hh with hh|⟨h1,h2⟩
  · change M 1 1 = 0 at hh
    rw [hh,mul_zero,zero_sub,neg_ne_zero,mul_ne_zero_iff] at hn
    exact Or.inl ⟨(high _ _).trans hh,(high _ _).trans_ne hn.2,(high _ _).trans_ne hn.1⟩
  change M 0 1 = 0 at h1
  change M 1 0 = 0 at h2
  rw [h1,zero_mul,sub_zero,mul_ne_zero_iff] at hn
  right
  refine ⟨fun i => (high _ _).trans_ne (by fin_cases i; exact hn.1; exact hn.2),?_⟩
  intro z hz
  have h := hthin _ hz
  have he : act t a G ![z 0,z 1,z 2] ≠ 0 := by rwa [Branch.eta]
  generalize z 0 = i,z 1 = j,z 2 = k at h he ⊢
  fin_cases i
  · exact (h rfl).1.trans (h rfl).2.symm
  fin_cases j <;> fin_cases k
  · rfl
  · exact (he ((high _ _).trans h1)).elim
  · exact (he ((high _ _).trans h2)).elim
  rfl

#print axioms normal
end
end SmithMixed.Flag.Joint.Biased
