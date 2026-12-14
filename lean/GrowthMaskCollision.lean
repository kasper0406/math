import GrowthSeedRobust

/-! A collision estimate for the matched labels of additive cyclic equality. -/
namespace GrowthMask
open Finset
noncomputable section

variable {H G : Type} [AddCommGroup G]
  {x y z : H → H → G}

def triangle (x y z : H → H → G) (i j k : H) := x i j + y j k + z k i

def Separates (x y z : H → H → G) : Prop :=
  ∀ i j k l m o h,
    x i j + y m o + z k l = triangle x y z l h k → i=l ∧ j=m ∧ k=o

/-- Only one endpoint of a collision needs the anchor equality. -/
theorem Separates.rigid (hs : Separates x y z) (h i j k l m o : H)
    (ht : triangle x y z l m o = triangle x y z l h o)
    (hc : x i j - y h k = x l m - y h o) :
    i=l ∧ j=m ∧ k=o := by
  apply hs i j k l m o h
  have he := add_right_cancel (show x l m + y m o + z o l =
    x l h + y h o + z o l from ht)
  unfold triangle
  rw [← sub_eq_zero] at hc he ⊢
  calc
    _ = (x i j - y h k - (x l m - y h o)) + (x l m + y m o - (x l h + y h o)) := by abel
    _ = 0 := by rw [hc,he,add_zero]

variable [Fintype H] [Fintype G] [DecidableEq G]

/-- At each anchor at most |G| triples repeat the anchored label. -/
theorem Separates.anchor (hs : Separates x y z) (h : H) :
    ∑ i, ∑ k, ∑ j, (if triangle x y z i j k = triangle x y z i h k then (1:ℝ) else 0)
      ≤ Fintype.card G := by
  let T (p : H × H × H) := triangle x y z p.1 p.2.2 p.2.1 = triangle x y z p.1 h p.2.1
  let B (p : H × H × H) := x p.1 p.2.2 - y h p.2.1
  have hf : Set.InjOn B (↑(univ.filter T)) := by
    rintro ⟨i,k,j⟩ _ ⟨l,o,m⟩ ht he
    obtain ⟨rfl,rfl,rfl⟩ := hs.rigid h i j k l m o (mem_filter.mp ht).2 he
    rfl
  have hp := card_le_univ ((univ.filter T).image B)
  rw [card_image_of_injOn hf] at hp
  have hv : (∑ p : H × H × H, if T p then (1:ℝ) else 0) ≤ Fintype.card G := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hp
  simpa only [Fintype.sum_prod_type,T] using hv

#print axioms Separates.anchor

omit [AddCommGroup G] in
/-- The squared multiplicities count coincidences of two triangle labels. -/
theorem multiplicity (t : H → G) (f : G → ℝ) :
    (∑ j, f (t j))^2 ≤
      (∑ h, ∑ j, if t j = t h then (1:ℝ) else 0) * ∑ d, (f d)^2 := by
  let m (d : G) := ∑ j, if t j = d then (1:ℝ) else 0
  have he (u : G → ℝ) : ∑ d, m d * u d = ∑ j, u (t j) := by
    simp only [m,sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm]
    simp
  have hm : (∑ d, m d ^ 2) = ∑ h, ∑ j, if t j = t h then (1:ℝ) else 0 := by
    simpa only [sq] using he m
  rw [← he f,← hm]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

omit [DecidableEq G] in
theorem Separates.square (hs : Separates x y z) (f : G → ℝ) :
    (∑ i, ∑ k, (∑ j, f (triangle x y z i j k))^2) ≤
      Fintype.card H * (Fintype.card G:ℝ) * ∑ d, (f d)^2 := by
  classical
  have hb (i k : H) := multiplicity (fun j => triangle x y z i j k) f
  refine (sum_le_sum fun i _ => sum_le_sum fun k _ => hb i k).trans ?_
  simp only [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have he := sum_le_sum (s:=univ) (fun h _ => hs.anchor h)
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  rw [sum_comm] at he
  exact le_trans (le_of_eq (sum_congr rfl fun i _ => sum_comm)) he

omit [DecidableEq G] in
theorem Separates.energy (hs : Separates x y z) (f : G → ℝ) :
    (∑ i, ∑ k, ∑ j, f (triangle x y z i j k))^2 ≤
      (Fintype.card H:ℝ)^3 * (Fintype.card G:ℝ) * ∑ d, (f d)^2 := by
  let u (p : H × H) := ∑ j, f (triangle x y z p.1 j p.2)
  have hb := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) u
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,
    Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,u] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_left (hs.square f) (by positivity)).trans ?_)
  exact le_of_eq (by ring)

omit [DecidableEq G] in
theorem Separates.min (hs : Separates x y z) (f : G → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hf : ∀ i j k, r ≤ f (triangle x y z i j k)) :
    (Fintype.card H:ℝ)^3 * r^2 ≤ (Fintype.card G:ℝ) * ∑ d, (f d)^2 := by
  by_cases hn : Nonempty H
  · have hh : (Fintype.card H:ℝ)^3 * r ≤ ∑ i, ∑ k, ∑ j, f (triangle x y z i j k) := by
      have hb := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun k _ =>
        sum_le_sum (s:=univ) fun j _ => hf i j k
      simp only [sum_const,card_univ,nsmul_eq_mul] at hb
      exact le_trans (le_of_eq (by ring)) hb
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (Fintype.card H:ℝ)^3 by positivity)
    have ht := le_trans (pow_le_pow_left₀ (by positivity) hh 2) (hs.energy f)
    convert ht using 1 <;> ring
  have : IsEmpty H := not_nonempty_iff.mp hn
  simp only [Fintype.card_of_isEmpty,Nat.cast_zero,zero_pow (by decide : 3 ≠ 0),zero_mul]
  positivity

#print axioms Separates.energy
#print axioms Separates.min
end
end GrowthMask
