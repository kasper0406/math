import SmithTensorCanonical
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Any violation of filtered balance gives exponentially cheap,
symmetry-canonical covers on all tensor powers. -/
namespace SmithMixed.Flag.Joint
open Price Matrix Finset Filter Topology
noncomputable section

variable {K L E I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E]
    {A : L → Type} [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {t : Chart E A} {c : I → E → K}
    {p : ∀ l, Law (A l)} {M : ∀ l, Matrix (A l) (A l) K}
    {z : ∀ l, A l → ℝ} {n : ℕ}

theorem tilt {D : Type} [Fintype D] (q : Law D) (w : D → ℝ) (hw : q.mean w < 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), q.mean (fun i => Real.exp (s * w i)) < 1 := by
  let f := fun s => q.mean (fun i => Real.exp (s * w i))
  have hd : HasDerivAt f (q.mean w) 0 :=
    HasDerivAt.fun_sum fun i _ => by
      simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (w i)).exp.const_mul (q.w i))
  have hz : f 0 = 1 := by simp [f,q.mean_const]
  filter_upwards [self_mem_nhdsWithin,hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hw)]
    with s hs hh
  simp only [smul_eq_mul,zero_add,hz] at hh
  exact sub_neg.mp (neg_of_mul_neg_right hh (inv_nonneg.mpr (le_of_lt hs)))

theorem violation (h : ¬ Balanced t c p) :
    ∃ M z, Admissible t c p M z ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ l, (p l).mean (Real.exp ∘ z l) ≤ ρ := by
  classical
  unfold Balanced at h
  push Not at h
  obtain ⟨N,hn,h⟩ := h
  rw [carries_iff] at h
  push Not at h
  obtain ⟨w,b,hb,hlt⟩ := h
  let m := ∑ l, (p l).mean (w l)
  let d := (b - m) / ((Fintype.card L : ℝ)+1)
  have hd : 0 < d := div_pos (sub_pos.mpr hlt) (by positivity)
  have he : d * ((Fintype.card L : ℝ)+1) = b - m := div_mul_cancel₀ _ (by positivity)
  let y := fun l i => w l i - ((p l).mean (w l) + d)
  have hy (l : L) : (p l).mean (y l) < 0 := by
    dsimp [y]
    simp only [sub_eq_add_neg,Law.mean_add,Law.mean_const]
    linarith
  obtain ⟨s,hs,hh⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    (eventually_all.mpr fun l => tilt (p l) (y l) (hy l))).exists
  let u := fun l i => s * y l i
  refine ⟨N,u,⟨hn,fun j x h => ?_⟩,?_⟩
  · have hx := hb x (active.mpr ⟨j,h⟩)
    simp only [u,y,← Finset.mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    apply mul_nonneg hs.le
    dsimp [m] at he
    linarith
  let F := fun l => (p l).mean (Real.exp ∘ u l)
  let S := insert (1/2:ℝ) (univ.image F)
  have h0 : (1/2:ℝ) ∈ S := mem_insert_self _ _
  have hn' : S.Nonempty := ⟨_,h0⟩
  refine ⟨S.max' hn',(show (0:ℝ) < 1/2 by norm_num).trans_le (le_max' _ _ h0),?_,
    fun l => le_max' _ _ (mem_insert_of_mem (mem_image_of_mem F (mem_univ l)))⟩
  rcases mem_insert.mp (S.max'_mem hn') with h' | h'
  · rw [h']; norm_num
  obtain ⟨l,_,hl⟩ := mem_image.mp h'
  rw [← hl]; exact hh l

abbrev Word (n : ℕ) (D : Type) := Fin n → D

def words (n : ℕ) {D : Type} [Fintype D] (q : Law D) : Law (Word n D) where
  w i := ∏ k, q.w (i k)
  nn i := prod_nonneg fun _ _ => q.nn _
  total := by
    simpa only [q.total,prod_const_one] using
      (Fintype.prod_sum (fun (_ : Fin n) i => q.w i)).symm

def tensorChart (n : ℕ) (t : Chart E A) : Chart (Word n E) (fun l => Word n (A l)) where
  ix l e k := t.ix l (e k)
  c e := ∑ k, t.c (e k)

def tensorCoeff (n : ℕ) (c : I → E → K) (j : Word n I) (e : Word n E) :=
  ∏ k, c (j k) (e k)

def tensorMove (n : ℕ) {D : Type} (M : Matrix D D K) :
    Matrix (Word n D) (Word n D) K :=
  Matrix.of fun i j => ∏ k, M (i k) (j k)

theorem tensor_adapted {D : Type} [Fintype D] [DecidableEq D]
    {M : Matrix D D K} {q : Law D} (hm : Adapted q M) :
    Adapted (words n q) (tensorMove n M) := by
  constructor
  · apply Matrix.det_ne_zero_of_right_inverse (B := tensorMove n M⁻¹)
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    have he := Fintype.prod_sum (fun k a => M (i k) a * M⁻¹ a (j k))
    simp only [← Matrix.mul_apply,mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hm.1),
      Matrix.one_apply,Fintype.prod_boole,← funext_iff,Finset.prod_mul_distrib] at he
    exact he.symm
  · intro i j h
    change ∏ k, M (i k) (j k) ≠ 0 at h
    change ∏ k, q.w (i k) ≤ ∏ k, q.w (j k)
    exact Finset.prod_le_prod₀ (fun _ _ => q.nn _) fun k hk =>
      hm.2 _ _ (prod_ne_zero_iff.mp h k hk)

omit [DecidableEq L] [∀ l, DecidableEq (A l)] [∀ l, Fintype (A l)] in
theorem tensor_act (t : Chart E A) (c : I → E → K) (M : ∀ l, Matrix (A l) (A l) K)
    (j : Word n I) (x : ∀ l, Word n (A l)) :
    act (tensorChart n t) (tensorCoeff n c j) (fun l => tensorMove n (M l)) x =
      ∏ k, act t (c (j k)) M (fun l => x l k) := by
  simp only [act,Fintype.prod_sum,prod_mul_distrib,tensorChart,tensorCoeff,tensorMove,of_apply]
  exact sum_congr rfl fun e _ => congrArg (_ * ·) prod_comm

omit [DecidableEq L] in
theorem tensor_admissible (h : Admissible t c p M z) (n : ℕ) :
    Admissible (tensorChart n t) (tensorCoeff n c) (fun l => words n (p l))
      (fun l => tensorMove n (M l)) (fun l i => ∑ k, z l (i k)) := by
  refine ⟨fun l => tensor_adapted (h.1 l),fun j x hx => ?_⟩
  rw [tensor_act] at hx
  rw [sum_comm]
  exact sum_nonneg fun k hk => h.2 (j k) (fun l => x l k) (prod_ne_zero_iff.mp hx k hk)

theorem tensor_expense {D : Type} [Fintype D] (q : Law D) (z : D → ℝ) (n : ℕ) :
    (words n q).mean (fun i => Real.exp (∑ k, z (i k))) = (q.mean (Real.exp ∘ z))^n := by
  simpa only [words,Law.mean,Function.comp_apply,Real.exp_sum,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin] using
    (Fintype.prod_sum (fun (_ : Fin n) i => q.w i * Real.exp (z i))).symm


theorem cheap_powers (hp : ∀ l i, 0 < (p l).w i) (h : ¬ Balanced t c p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ n : ℕ, ∃ N w,
      Admissible (tensorChart n t) (tensorCoeff n c) (fun l => words n (p l)) N w ∧
      expense (fun l => words n (p l)) w ≤ (Fintype.card L : ℝ) * ρ^n ∧
      ∀ P, Admissible (tensorChart n t) (tensorCoeff n c) (fun l => words n (p l)) P w →
        ∀ l, (P l * (N l)⁻¹).BlockTriangular (fun i => -w l i) := by
  obtain ⟨M,z,hm,ρ,hρ,hρ',hh⟩ := violation h
  refine ⟨ρ,hρ,hρ',fun n => ?_⟩
  obtain ⟨N,w,ha,hb,hc⟩ := canonical
    (fun l i => show 0 < ∏ k, (p l).w (i k) from prod_pos fun k _ => hp l (i k)) (tensor_admissible hm n)
  refine ⟨N,w,ha,hb.trans ?_,hc⟩
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun l _ => ?_
  rw [Function.comp_def,tensor_expense]
  exact pow_le_pow_left₀ (sum_nonneg fun i _ =>
    mul_nonneg ((p l).nn i) (Real.exp_pos _).le) (hh l) n

#print axioms violation
#print axioms tensor_act
#print axioms cheap_powers
end
end SmithMixed.Flag.Joint
