import GrowthMaskOrder

/-! A group-free count using only records of products and anchored ratios. -/
namespace GrowthMask
open Finset
noncomputable section

variable {H P Q : Type} [Fintype H] [Fintype P] [Fintype Q]
    {t : H → H → H → P} {b : H → H → H → H → Q}

def Output (t : H → H → H → P) : Prop :=
  ∀ i j k l m o, t i j k = t l m o → i=l ∧ k=o

def Unique (t : H → H → H → P) (b : H → H → H → H → Q) : Prop :=
  ∀ h i j k l m o, t l m o = t l h o → b h i j k = b h l m o → i=l ∧ j=m ∧ k=o

omit [Fintype P] in
theorem Unique.anchor [DecidableEq P] (hu : Unique t b) (h : H) :
    ∑ i, ∑ k, ∑ j, (if t i j k = t i h k then (1:ℝ) else 0)
      ≤ Fintype.card Q := by
  classical
  let T (p : H × H × H) := t p.1 p.2.2 p.2.1 = t p.1 h p.2.1
  let B (p : H × H × H) := b h p.1 p.2.2 p.2.1
  have hf : Set.InjOn B (↑(univ.filter T)) := by
    rintro ⟨i,k,j⟩ _ ⟨l,o,m⟩ ht he
    obtain ⟨rfl,rfl,rfl⟩ := hu h i j k l m o (mem_filter.mp ht).2 he
    rfl
  have hp := card_le_univ ((univ.filter T).image B)
  rw [card_image_of_injOn hf] at hp
  have hv : (∑ p : H × H × H, if T p then (1:ℝ) else 0) ≤ Fintype.card Q := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hp
  simpa only [Fintype.sum_prod_type,T] using hv

omit [Fintype P] in
theorem Unique.collisions [DecidableEq P] (hu : Unique t b) (hd : Output t) :
    (∑ l, ∑ k, ∑ h, ∑ i, ∑ o, ∑ j,
      if t i j o = t l h k then (1:ℝ) else 0) ≤
      (Fintype.card H:ℝ)*Fintype.card Q := by
  classical
  have he (l k h : H) :
      (∑ i, ∑ o, ∑ j, if t i j o = t l h k then (1:ℝ) else 0) =
      ∑ j, if t l j k = t l h k then (1:ℝ) else 0 := by
    refine (sum_eq_single l ?_ (by simp)).trans (sum_eq_single k ?_ (by simp))
    · intro i _ hi
      refine sum_eq_zero fun o _ => sum_eq_zero fun j _ => ite_eq_right ?_
      exact fun ha => hi (hd i j o l h k ha).1
    · intro o _ ho
      refine sum_eq_zero fun j _ => ite_eq_right ?_
      exact fun ha => ho (hd l j o l h k ha).2
  have hb := sum_le_sum (s:=univ) (fun h _ => hu.anchor h)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hb
  simp only [he]
  exact le_trans (le_of_eq (sum_congr rfl fun _ _ => sum_comm)) hb

theorem Unique.order (hu : Unique t b) (hd : Output t) :
    Fintype.card H ^ 5 ≤ Fintype.card Q * Fintype.card P := by
  classical
  by_cases hn : Nonempty H
  · let T (p : H × H × H) := t p.1 p.2.2 p.2.1
    have hh := multiplicity T (fun _ => 1)
    simp only [one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,
      Nat.cast_mul,Fintype.sum_prod_type,T] at hh
    have hb := hh.trans (mul_le_mul_of_nonneg_right (hu.collisions hd) (by positivity))
    have ht : (Fintype.card H:ℝ)^5 ≤ (Fintype.card Q:ℝ)*Fintype.card P := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card H by positivity)
      convert hb using 1 <;> ring
    exact_mod_cast ht
  have : IsEmpty H := not_nonempty_iff.mp hn
  simp

#print axioms Unique.order
end
end GrowthMask
