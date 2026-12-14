import SmithUniformPassive
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Weighted bipartite support tests by empty rectangles. -/
namespace SmithMixed.Flag.Bridge
open Price Finset Matrix
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] (p : Law A) (q : Law B)

open scoped Classical in
def ind (P : A → Prop) (i : A) : ℝ := if P i then 1 else 0
def mass (P : A → Prop) := p.mean (ind P)

theorem mass_not (P : A → Prop) : mass p (fun i => ¬P i) = 1 - mass p P := by
  classical
  have he (i : A) : ind (fun i => ¬P i) i = 1 - ind P i := by
    by_cases h : P i <;> simp [ind,h]
  simp only [mass,Law.mean,he,mul_sub,mul_one,sum_sub_distrib,p.total]

theorem of_tails (g : A → ℝ)
    (h : ∀ a : ℝ, (∑ i, if a ≤ p.w i then g i else 0) ≤ 0) : p.mean g ≤ 0 := by
  let s := insert (0:ℝ) (univ.image p.w)
  have h0 : 0 ∈ s := mem_insert_self _ _
  have hs (i : A) : p.w i ∈ s := mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  have he (i : A) : min (p.w i) (s.max' ⟨0,h0⟩) = p.w i := min_eq_left (le_max' s _ (hs i))
  simpa only [he,Law.mean] using clipped_le h s h0 (fun i _ => hs i)

theorem box_bound (g : A × B → ℝ)
    (h : ∀ a b : ℝ, (∑ i : A × B, if a ≤ p.w i.1 ∧ b ≤ q.w i.2 then g i else 0) ≤ 0) :
    (p.prod q).mean g ≤ 0 := by
  rw [Law.prod_mean]
  apply of_tails
  intro a
  have h' : q.mean (fun j => ∑ i, if a ≤ p.w i then g (i,j) else 0) ≤ 0 := by
    apply of_tails
    intro b
    simpa only [Fintype.sum_prod_type,ite_and,ite_sum_zero] using
      (show (∑ j, ∑ i, if b ≤ q.w j then (if a ≤ p.w i then g (i,j) else 0) else 0) ≤ 0 by
        have hh := h a b
        rw [Fintype.sum_prod_type,sum_comm] at hh
        refine le_trans (sum_le_sum fun j _ => sum_le_sum fun i _ => ?_) hh
        split_ifs <;> simp_all)
  unfold Law.mean at *
  simp only [mul_sum,mul_ite,mul_zero] at h'
  rw [sum_comm] at h'
  simpa only [ite_sum_zero] using h'

theorem prod_swap (g : B × A → ℝ) :
    (p.prod q).mean (fun x => g x.swap) = (q.prod p).mean g := by
  simp only [Law.mean,Law.prod,Fintype.sum_prod_type,Prod.swap_prod_mk]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem distribution {u : A → ℝ} {v : B → ℝ}
    (h : ∀ t, mass p (fun i => t ≤ u i) ≤ mass q (fun j => t ≤ v j)) :
    p.mean u ≤ q.mean v := by
  classical
  let S := (univ.image u) ∪ (univ.image v)
  have hn : S.Nonempty := by
    obtain ⟨i,_⟩ := exists_ne_zero_of_sum_ne_zero (p.total.trans_ne one_ne_zero)
    exact ⟨u i,mem_union_left _ (mem_image_of_mem _ (mem_univ i))⟩
  let c := S.min' hn
  have hu (i : A) : u i ∈ S := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have hv (j : B) : v j ∈ S := mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  have clip (s : Finset ℝ) (hc : c ∈ s)
      (hs : ∀ i ∈ S, i ≤ s.max' ⟨c,hc⟩ → i ∈ s) :
      p.mean (fun i => min (u i) (s.max' ⟨c,hc⟩)) ≤
      q.mean (fun j => min (v j) (s.max' ⟨c,hc⟩)) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      let b := s.max' ⟨c,hc⟩
      have hb : b ∈ s := s.max'_mem _
      rcases (show c ≤ b from le_max' s _ hc).eq_or_lt with he | hp
      · have hu' (i : A) : c ≤ u i := min'_le S _ (hu i)
        have hv' (i : B) : c ≤ v i := min'_le S _ (hv i)
        change p.mean (fun i => min (u i) b) ≤ q.mean (fun i => min (v i) b)
        simp only [← he,min_eq_right (hu' _),min_eq_right (hv' _),Law.mean_const,le_refl]
      let t := s.erase b
      have ht : c ∈ t := mem_erase.mpr ⟨hp.ne,hc⟩
      let a := t.max' ⟨c,ht⟩
      have ha : a ∈ t := t.max'_mem _
      have hab : a < b := lt_of_le_of_ne (le_max' s _ (mem_erase.mp ha).2) (mem_erase.mp ha).1
      have ht' (i) (hi : i ∈ S) (hle : i ≤ a) : i ∈ t :=
        mem_erase.mpr ⟨(hle.trans_lt hab).ne,hs _ hi (hle.trans hab.le)⟩
      have he (i) (hi : i ∈ S) :
          min i b = min i a + (b-a) * (if b ≤ i then 1 else 0) := by
        rcases le_or_gt b i with hz | hz
        · rw [min_eq_right hz,min_eq_right (hab.le.trans hz),ite_eq_left hz]
          ring
        have hk : i ≤ a := le_max' t _ (mem_erase.mpr ⟨hz.ne,hs _ hi hz.le⟩)
        rw [min_eq_left hz.le,min_eq_left hk,ite_eq_right hz.not_ge,mul_zero,add_zero]
      have hsum := add_le_add (ih t (erase_ssubset hb) ht ht')
        (mul_le_mul_of_nonneg_left (h b) (sub_nonneg.mpr hab.le))
      change p.mean (fun i => min (u i) b) ≤ q.mean (fun i => min (v i) b)
      simp only [fun i => he _ (hu i),fun j => he _ (hv j),Law.mean_add]
      simpa only [mass,Law.mean,ind,Finset.mul_sum,mul_left_comm (b-a)] using hsum
  simpa only [min_eq_left (le_max' S _ (hu _)), min_eq_left (le_max' S _ (hv _))]
    using clip S (S.min'_mem hn) (fun _ hi _ => hi)

theorem of_cuts {R : A → B → Prop} (h : ∀ P Q, (∀ i j, P i → Q j → ¬ R i j) →
    mass p P + mass q Q ≤ 1) {u : A → ℝ} {v : B → ℝ} {b : ℝ}
    (hb : ∀ i j, R i j → b ≤ u i + v j) : b ≤ p.mean u + q.mean v := by
  have hd : p.mean (fun i => b-u i) ≤ q.mean v := by
    apply distribution
    intro t
    have H := h (fun i => t ≤ b-u i) (fun j => ¬t ≤ v j)
      (fun i j hi hj hr => hj (by linarith [hb i j hr]))
    rw [mass_not] at H
    linarith
  simp only [Law.mean,mul_sub,sum_sub_distrib,← sum_mul,p.total,one_mul] at hd
  unfold Law.mean
  linarith

#print axioms of_cuts
#print axioms box_bound
end
end SmithMixed.Flag.Bridge
