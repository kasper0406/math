import SmithTensorAlternant
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecificLimits.Normed

/-! A finite type class at its exact expected counts has mass at least
one over the number of possible count profiles. -/
namespace SmithMixed.Flag.Joint.BlockWord
open Price Finset Filter Topology
open scoped Nat
noncomputable section

variable {D A : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]

abbrev Fiber (x : A → D) (i : D) := {a // x a = i}

def profile (x : A → D) (i : D) : Fin (Fintype.card A + 1) :=
  ⟨Fintype.card (Fiber x i), Nat.lt_succ_of_le (Fintype.card_subtype_le _)⟩

abbrev Anagrams (x : A → D) := {y : A → D // profile y = profile x}

omit [Fintype D] [DecidableEq A] in
theorem profile_sum (x : A → D) [Fintype D] :
    ∑ i, (profile x i).val = Fintype.card A := by
  simpa only [profile,sum_const,card_univ,smul_eq_mul,mul_one] using
    (Fintype.sum_fiberwise x (fun _ => (1:ℕ)))

omit [Fintype D] [DecidableEq A] in
def reorder (x : A → D) (y : Anagrams x) : Equiv.Perm A :=
  Equiv.ofFiberEquiv (f := y.val) (g := x)
    (fun i => Fintype.equivOfCardEq (congrArg Fin.val (congrFun y.property i)))

omit [Fintype D] [DecidableEq A] in
theorem reordered (x : A → D) (y : Anagrams x) (a : A) :
    x (reorder x y a) = y.val a := Equiv.ofFiberEquiv_map _ _

omit [Fintype D] [DecidableEq A] in
def split_perm (x : A → D) (y : Anagrams x) :
    (∀ i, Fiber y.val i ≃ Fiber x i) ≃
      {τ : Equiv.Perm A // (fun a => x (τ a)) = y.val} where
  toFun e := ⟨Equiv.ofFiberEquiv e,funext (Equiv.ofFiberEquiv_map e)⟩
  invFun τ i := τ.val.subtypeEquiv (fun a => by rw [← congrFun τ.property a])
  left_inv e := by
    funext i
    ext ⟨a,ha⟩
    subst i
    rfl
  right_inv τ := by
    apply Subtype.ext
    ext a
    rfl

theorem anagram_count (x : A → D) :
    (Fintype.card (Anagrams x)) * ∏ i, ((profile x i).val)! = (Fintype.card A)! := by
  let f : Equiv.Perm A → Anagrams x := fun τ => ⟨fun a => x (τ a),by
    funext i
    apply Fin.ext
    exact Fintype.card_congr (τ.subtypeEquiv (fun _ => Iff.rfl))⟩
  have he (y : Anagrams x) : Fintype.card {τ // f τ = y} = ∏ i, ((profile x i).val)! := by
    let e : {τ // f τ = y} ≃ {τ : Equiv.Perm A // (fun a => x (τ a)) = y.val} :=
      Equiv.subtypeEquiv (Equiv.refl _) (fun _ => Subtype.ext_iff)
    rw [Fintype.card_congr e,Fintype.card_congr (split_perm x y).symm,Fintype.card_pi]
    exact prod_congr rfl fun i _ =>
      (Fintype.card_equiv (Fintype.equivOfCardEq (congrArg Fin.val (congrFun y.property i)))).trans
       (congrArg Nat.factorial (congrArg Fin.val (congrFun y.property i)))
  have hh := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma,Fintype.card_perm] at hh
  simpa only [he,sum_const,card_univ,smul_eq_mul] using hh

def mass (p : Law D) (x : A → D) := ∏ a, p.w (x a)

omit [DecidableEq A] in
theorem mass_profile (p : Law D) (x : A → D) :
    mass p x = ∏ i, (p.w i)^((profile x i).val) := by
  simpa only [mass,profile,Fiber,prod_const,card_univ] using (Fintype.prod_fiberwise' x p.w).symm

theorem mode_point (m j : ℕ) :
    (m:ℝ)^j / ((j)! : ℝ) ≤ (m:ℝ)^m / ((m)! : ℝ) := by
  let f := fun j : ℕ => (m:ℝ)^j / ((j)! : ℝ)
  have he (k : ℕ) : f (k+1) = f k * (m / ((k:ℝ)+1)) := by
    simp only [f,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rw [div_mul_div_comm,mul_comm ((k)! : ℝ)]
  have hnn (k : ℕ) : 0 ≤ f k := by unfold f; positivity
  rcases le_total j m with hl | hl
  · have hh (i : ℕ) (h : j ≤ i) : i ≤ m → f j ≤ f i := by
      induction i, h using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ k hk ih =>
        intro h'
        apply (ih (Nat.le_of_succ_le h')).trans
        rw [he]
        exact le_mul_of_one_le_right (hnn k)
          ((one_le_div (by positivity)).mpr (by exact_mod_cast h'))
    exact hh m hl le_rfl
  · have hh : AntitoneOn f (Set.Ici m) := by
      exact antitoneOn_nat_Ici_of_succ_le (fun k hk => by
        rw [he]
        exact mul_le_of_le_one_right (hnn k)
          ((div_le_one (by positivity)).mpr (by exact_mod_cast (show m ≤ k+1 from Nat.le_succ_of_le hk))))
    exact hh (Set.mem_Ici.mpr le_rfl) hl hl


def prob (p : Law D) (x : A → D) := (Fintype.card (Anagrams x) : ℝ) * mass p x

theorem scaled_prob (p : Law D) (x : A → D) :
    (Fintype.card A : ℝ)^(Fintype.card A) * prob p x =
    ((Fintype.card A)! : ℝ) * ∏ i,
      (((Fintype.card A : ℝ) * p.w i)^((profile x i).val) / (((profile x i).val)! : ℝ)) := by
  let m := Fintype.card A
  have hn : (Fintype.card (Anagrams x) : ℝ) * (∏ i, (((profile x i).val)! : ℝ)) =
      ((Fintype.card A)! : ℝ) := by exact_mod_cast anagram_count x
  have hp : (∏ i, (((profile x i).val)! : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => by positivity
  rw [prob,mass_profile,prod_div_distrib]
  simp only [mul_pow,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,profile_sum]
  rw [← hn]
  field_simp

theorem mode (p : Law D) (x : A → D)
    (hx : ∀ i, (Fintype.card A : ℝ) * p.w i = ((profile x i).val : ℝ))
    (y : A → D) : prob p y ≤ prob p x := by
  have hp : 0 < (Fintype.card A : ℝ)^(Fintype.card A) := by
    rcases Nat.eq_zero_or_pos (Fintype.card A) with he | he
    · simp [he]
    · positivity
  apply le_of_mul_le_mul_left _ hp
  rw [scaled_prob,scaled_prob]
  simp only [hx]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun i _ => mode_point _ _)) (by positivity)

theorem exact_mass (p : Law D) (x : A → D)
    (hx : ∀ i, (Fintype.card A : ℝ) * p.w i = ((profile x i).val : ℝ)) :
    1 ≤ ((Fintype.card A : ℝ) + 1)^(Fintype.card D) * prob p x := by
  have hs : ∑ y : A → D, mass p y = 1 := by
    simpa only [mass,p.total,prod_const_one] using
      (Fintype.prod_sum (fun (_ : A) i => p.w i)).symm
  have hh (s : D → Fin (Fintype.card A+1)) :
      ∑ y : {y : A → D // profile y = s}, mass p y.val ≤ prob p x := by
    by_cases hn : ∃ y : A → D, profile y = s
    · obtain ⟨z,rfl⟩ := hn
      have hh (y : Anagrams z) : mass p y.val = mass p z := by
        rw [mass_profile,mass_profile,y.property]
      refine le_trans (le_of_eq ?_) (mode p x hx z)
      change ∑ y : Anagrams z, mass p y.val = prob p z
      simp only [hh,sum_const,card_univ,nsmul_eq_mul,prob]
    have hi : IsEmpty {y : A → D // profile y = s} := ⟨fun y => hn ⟨_,y.property⟩⟩
    rw [Fintype.sum_empty]
    exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => p.nn _)
  have he := sum_le_sum (s := univ) (fun s _ => hh s)
  rw [Fintype.sum_fiberwise profile (mass p),hs,sum_const,card_univ,Fintype.card_fun,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at he
  exact he

#print axioms anagram_count
#print axioms exact_mass
end
end SmithMixed.Flag.Joint.BlockWord
