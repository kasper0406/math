import SmithLiftPower

/-! The two auxiliary endpoint inputs are encoded by one fixed
algebra-valued form. Its length stays unchanged under iteration. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {L K R E I : Type} [Field K] [Ring R] [Algebra K R] [Fintype E] [Fintype I]
    {A : L → Type} {n : ℕ} {a : L → ℕ} {C : Changes K R A}

def closeForm (C : Changes K R A) (F : ArrayForm I n A R) (G : Grid a A → R)
    (j : Word n I) (x : Extended n a A) := C.read (splice (F j) G x)

omit [Fintype I] in
theorem close_apply (C : Changes K R A) (F : ArrayForm I n A R) (G : Grid a A → R)
    (j : Word n I) (x : Regular n A) (u : Grid a A) :
    closeForm C F G j (fun l => Fin.append (x l) (u l)) = C.read (F j x * G u) := by
  unfold closeForm splice front back
  simp only [fstW_append,sndW_append]

theorem close_eval (t : Chart E A) (c : I → E → K) (C : Changes K R A)
    (F : ArrayForm I n A R) (G : Grid a A → R) (u : Grid a A) :
    ∑ j, evaluate t c j u (closeForm C F G j) = C.read (contract t c F * G u) := by
  simp only [evaluate,close_apply,contract,insertData,sum_mul,smul_mul_assoc,map_sum,
    map_smul,smul_eq_mul]

variable [DecidableEq L] [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {f b : ∀ l, A l → ℕ} {t : Chart E A} {c : I → E → K} {p : ∀ l, Law (A l)}
    {r : R} {G : Grid a A → R}

theorem Cov.read_diagonal (h : Cov C f b G) (l : L) (x : Grid a A) :
    torus (b l) (fun u => C.read (G (Function.update x l u))) := by
  intro y i j z hz
  have he := congrArg C.read (h.diag l x y i j z hz)
  simpa only [map_smul,smul_eq_mul,C.read_β] using he

theorem Cov.read_unit (h : Cov C f b G) (l : L) (x : Grid a A)
    (i j : A l) (hij : f l i < f l j) (u : Word (a l) (A l)) :
    shear i j (fun y => C.read (G (Function.update x l y))) u = C.read (G (Function.update x l u)) := by
  classical
  have he := congrArg C.read (h.unit l x i j hij u)
  simpa only [shear,substitute,map_sum,apply_ite C.read,map_zero,C.read_α] using he

variable [Fintype L]

/-- It suffices that the fixed endpoint form detects arbitrarily high
powers. In particular one nonzero value suffices at the identity. -/
theorem Realizes.lift (h : Realizes C f t c p n r) (hn : 0 < n)
    (hf : ∀ l, Function.Injective (f l))
    (hG : Cov C f (fun _ _ => 0) G)
    (he : ∀ J : ℕ, ∃ k > J, ∃ u, C.read (r^k * G u) ≠ 0) :
    Lift t c p := by
  classical
  intro B
  obtain ⟨k,hk,u,hu⟩ := he (∑ l, B * (a l+1))
  have hk' : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hk
  obtain ⟨d,F,hd,hF,hc⟩ := h.pow k hk'
  have hg (j : Word (k*n) I) : Cov C f d (splice (F j) G) := by
    simpa only [Nat.add_zero] using (hF j).splice hG
  refine ⟨k*n,mul_pos hk' hn,a,f,d,closeForm C F G,(fun _ x => if x = u then 1 else 0),
    hf,fun l => ?_,hd,fun j l x => (hg j).read_diagonal l x,
    fun j l x i k h y => (hg j).read_unit l x i k h y,?_⟩
  · have le := single_le_sum (f := fun l => B*(a l+1)) (fun _ _ => Nat.zero_le _) (mem_univ l)
    exact le.trans (hk.le.trans (Nat.le_mul_of_pos_right _ hn))
  simpa only [ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,close_eval,hc] using hu

theorem Realizes.one_lift (h : Realizes C f t c p n (1:R)) (hn : 0 < n)
    (hf : ∀ l, Function.Injective (f l)) (hG : Cov C f (fun _ _ => 0) G)
    (he : ∃ u, C.read (G u) ≠ 0) : Lift t c p := by
  apply h.lift hn hf hG
  intro J
  exact ⟨J+1,lt_add_one _,by simpa using he⟩

#print axioms close_eval
#print axioms Realizes.lift
#print axioms Realizes.one_lift
end
end SmithMixed.Flag.Joint.Highest
