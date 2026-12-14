import GrowthFraction

/-! Quadratic minimization in a capped base polytope. Any blocked
improving exchange has a tight-set witness. -/
namespace GrowthJoint
open Finset
noncomputable section

variable {τ : Type} [Fintype τ] [DecidableEq τ]

def base (r : Finset τ → ℝ) (c : τ → ℝ) : Set (τ → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ c i) ∧ (∀ a, ∑ i ∈ a, x i ≤ r a) ∧
    ∑ i, x i = r univ}

def gap (x y : τ → ℝ) : ℝ := ∑ t, (x t - y t)^2

omit [DecidableEq τ] in
theorem gap_comm (x y : τ → ℝ) : gap x y = gap y x :=
  sum_congr rfl fun _ _ => by ring

omit [DecidableEq τ] in
theorem compact (r : Finset τ → ℝ) (c : τ → ℝ) : IsCompact (base r c) := by
  let A : Set (τ → ℝ) := ⋂ a : Finset τ, {x | ∑ i ∈ a, x i ≤ r a}
  have ha : IsClosed A :=
    isClosed_iInter fun _ => isClosed_le (continuous_finsetSum _ fun i _ =>
      continuous_apply i) continuous_const
  have hb : IsClosed {x : τ → ℝ | ∑ i, x i = r univ} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have he : base r c =
      Set.Icc (0 : τ → ℝ) c ∩ (A ∩ {x : τ → ℝ | ∑ i, x i = r univ}) := by
    ext x
    simp only [base,Set.mem_ofPred,Set.mem_inter_iff,A,Set.mem_iInter,Set.mem_Icc,
      Pi.le_def,Pi.zero_apply,forall_and]
  rw [he]
  exact isCompact_Icc.inter_right (ha.inter hb)

omit [DecidableEq τ] in
theorem closest (r s : Finset τ → ℝ) (c : τ → ℝ)
    (hr : (base r c).Nonempty) (hs : (base s c).Nonempty) :
    ∃ x ∈ base r c, ∃ y ∈ base s c,
      (∀ z ∈ base r c, gap x y ≤ gap z y) ∧ (∀ z ∈ base s c, gap y x ≤ gap z x) := by
  let f := fun p : (τ → ℝ) × (τ → ℝ) => gap p.1 p.2
  have hf : Continuous f := by unfold f gap; fun_prop
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hm⟩ :=
    ((compact r c).prod (compact s c)).exists_isMinOn (hr.prod hs) hf.continuousOn
  refine ⟨x,hx,y,hy,fun z hz => hm (show (z,y) ∈ _ from ⟨hz,hy⟩),?_⟩
  intro z hz
  rw [gap_comm y,gap_comm z]
  exact hm (show (x,z) ∈ _ from ⟨hx,hz⟩)

def move (x : τ → ℝ) (i j : τ) (d : ℝ) (t : τ) :=
  x t + (if t=j then d else 0) - (if t=i then d else 0)

omit [Fintype τ] in
theorem sum_move (x : τ → ℝ) (i j : τ) (d : ℝ) (a : Finset τ) :
    ∑ t ∈ a, move x i j d t =
      (∑ t ∈ a, x t) + (if j ∈ a then d else 0) - (if i ∈ a then d else 0) := by
  simp [move,sum_sub_distrib,sum_add_distrib]

theorem improve (x y : τ → ℝ) (i j : τ) {d : ℝ} (hd : 0 < d)
    (he : d < (x i - y i) - (x j - y j)) : gap (move x i j d) y < gap x y := by
  have hij : i ≠ j := by rintro rfl; linarith
  have h (t : τ) :
      (move x i j d t - y t)^2 = (x t - y t)^2 +
        (if t=j then 2*d*(x j - y j)+d^2 else 0) -
        (if t=i then 2*d*(x i - y i)-d^2 else 0) := by
    unfold move
    by_cases hj : t = j
    · subst t
      simp only [ite_true,ite_eq_right (Ne.symm hij)]
      ring
    by_cases hi : t = i
    · subst t
      simp only [ite_true,ite_eq_right hij]
      ring
    simp [hj,hi]
  unfold gap
  simp_rw [h]
  rw [sum_sub_distrib,sum_add_distrib]
  simp only [sum_ite_eq',mem_univ,ite_true]
  linarith only [mul_lt_mul_of_pos_left he hd]

theorem exchange (r : Finset τ → ℝ) (c x y : τ → ℝ) (hx : x ∈ base r c)
    (hm : ∀ z ∈ base r c, gap x y ≤ gap z y)
    (i j : τ) (hi : 0 < x i) (hj : x j < c j) (he : x j - y j < x i - y i) :
    ∃ a : Finset τ, j ∈ a ∧ i ∉ a ∧ ∑ t ∈ a, x t = r a := by
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ he
  let slack := fun a => r a - ∑ t ∈ a, x t
  let F := univ.filter (fun a : Finset τ => j ∈ a ∧ i ∉ a)
  obtain ⟨a,ha,hl⟩ := exists_min_image F slack ⟨{j},by simp [F,hij]⟩
  refine ⟨a,(mem_filter.mp ha).2.1,(mem_filter.mp ha).2.2,?_⟩
  by_contra hne
  have hp := sub_pos.mpr (lt_of_le_of_ne (hx.2.1 a) hne)
  let d := min (min (x i) (c j - x j)) (min (slack a) (((x i - y i) - (x j - y j))/2))
  have hd : 0 < d := lt_min (lt_min hi (sub_pos.mpr hj))
    (lt_min hp (half_pos (sub_pos.mpr he)))
  have hi' : d ≤ x i := (min_le_left _ _).trans (min_le_left _ _)
  have hj' : d ≤ c j - x j := (min_le_left _ _).trans (min_le_right _ _)
  have ha' : d ≤ slack a := (min_le_right _ _).trans (min_le_left _ _)
  have he' : d < (x i - y i) - (x j - y j) :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self (sub_pos.mpr he))
  apply (improve x y i j hd he').not_ge
  apply hm
  refine ⟨?_,?_,?_⟩
  · intro t
    by_cases hit : t=i
    · subst t
      simp only [move,ite_true,ite_eq_right hij,add_zero]
      exact ⟨sub_nonneg.mpr hi',(sub_le_self _ hd.le).trans (hx.1 _).2⟩
    by_cases hjt : t=j
    · subst t
      simp only [move,ite_true,ite_eq_right hit,sub_zero]
      exact ⟨add_nonneg (hx.1 _).1 hd.le,by linarith only [hj']⟩
    simpa [move,hit,hjt] using hx.1 t
  · intro b
    rw [sum_move]
    by_cases h : j ∈ b ∧ i ∉ b
    · have h' := ha'.trans (hl b (mem_filter.mpr ⟨mem_univ _,h⟩))
      rw [ite_eq_left h.1,ite_eq_right h.2]
      unfold slack at h'
      linarith only [h']
    split_ifs <;> first | linarith only [hx.2.1 b,hd] | grind
  · rw [sum_move,hx.2.2]
    simp

#print axioms closest
#print axioms exchange
end
end GrowthJoint
