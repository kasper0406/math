import GrowthGridMass

/-! A small cluster and a separated target in any finite real or complex grid. -/
namespace GrowthGrid
open Finset
noncomputable section

private theorem strips {V : Type*} {A : Finset V} (ha : A.Nonempty)
    {D : ℝ} (hd : 0 < D) (f : V → ℝ)
    (hf : ∀ x ∈ A, ∀ y ∈ A, |f x - f y| ≤ D) :
    ∃ b : V → ℕ, (∀ x ∈ A, b x ∈ range 92) ∧
      ∀ x ∈ A, ∀ y ∈ A, b x = b y → |f x - f y| ≤ D/91 := by
  obtain ⟨z,hz,hmin⟩ := A.exists_min_image f ha
  let q (x) := 91 * (f x - f z) / D
  have hn (x) (hx : x ∈ A) : 0 ≤ q x :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hmin x hx))) hd.le
  refine ⟨fun x => ⌊q x⌋₊,fun x hx => ?_,fun x hx y hy he => ?_⟩
  · rw [mem_range,Nat.floor_lt (hn x hx)]
    unfold q
    apply (div_lt_iff₀ hd).mpr
    push_cast
    linarith only [(abs_le.mp (hf x hx z hz)).2,hd]
  · have hh (u) (hu : u ∈ A) (v) (heq : ⌊q u⌋₊ = ⌊q v⌋₊) : f v - f u ≤ D / 91 := by
      have hv := Nat.lt_floor_add_one (q v)
      rw [← heq] at hv
      have he' : q v - q u < 1 := by linarith only [hv,Nat.floor_le (hn u hu)]
      unfold q at he'
      rw [← sub_div,div_lt_iff₀ hd] at he'
      linarith only [he']
    exact abs_le.mpr ⟨by linarith only [hh x hx y he],hh y hy x he.symm⟩

private theorem crowd {V : Type*} {A : Finset V} {B : Finset (ℕ × ℕ)} (b : V → ℕ × ℕ)
    (hB : B.Nonempty) (hb : ∀ x ∈ A, b x ∈ B) :
    ∃ C ⊆ A, A.card ≤ B.card * C.card ∧ ∀ x ∈ C, ∀ y ∈ C, b x = b y := by
  obtain ⟨i,_,ht⟩ := B.exists_max_image (fun v => (A.filter fun x => b x = v).card) hB
  refine ⟨_,filter_subset (fun x => b x = i) A,?_,fun x hx y hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
  have he := sum_le_sum ht
  have hs : A.filter (fun x => b x ∈ B) = A := filter_true_of_mem hb
  rw [sum_card_fiberwise_eq_card_filter,hs] at he
  rw [sum_const,nsmul_eq_mul] at he
  exact he

theorem boxes {K : Type*} [RCLike K] {A : Finset K} (ha : 2 ≤ A.card) :
    ∃ (ε : ℝ) (i k : K) (T : Finset K), 0 < ε ∧ i ∈ A ∧ k ∈ A ∧ i ≠ k ∧
      (∀ x ∈ A, ∀ y ∈ A, ‖x-y‖ ≤ 64*ε) ∧ 32*ε ≤ ‖k-i‖ ∧ T ⊆ A ∧
      (∀ j ∈ T, j ≠ i ∧ j ≠ k ∧ ‖i-j‖ ≤ ε) ∧ A.card ≤ 8464 * (T.card+1) := by
  classical
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp ha
  have hn : A.Nonempty := ⟨x,hx⟩
  obtain ⟨⟨a,b⟩,hab,hmax⟩ := (A ×ˢ A).exists_max_image
    (fun p => ‖p.1 - p.2‖) (hn.product hn)
  obtain ⟨ha',hb⟩ := mem_product.mp hab
  let D := ‖a-b‖
  have hs (u) (hu : u ∈ A) (v) (hv : v ∈ A) : ‖u-v‖ ≤ D :=
    hmax (u,v) (mem_product.mpr ⟨hu,hv⟩)
  have hd : 0 < D := (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)).trans_le (hs x hx y hy)
  obtain ⟨r,hr,hre⟩ := strips hn hd RCLike.re (fun u hu v hv => by
    rw [← map_sub]; exact (RCLike.abs_re_le_norm _).trans (hs u hu v hv))
  obtain ⟨s,hs',him⟩ := strips hn hd RCLike.im (fun u hu v hv => by
    rw [← map_sub]; exact (RCLike.abs_im_le_norm _).trans (hs u hu v hv))
  let B := range 92 ×ˢ range 92
  have hB : B.Nonempty := ⟨(0,0),by simp [B]⟩
  have hc : B.card = 8464 := by simp [B]
  obtain ⟨C,hC,hc',he⟩ := crowd (A:=A) (fun z => (r z,s z)) hB
    (fun z hz => by simp only [B,mem_product]; exact ⟨hr z hz,hs' z hz⟩)
  rw [hc] at hc'
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < C.card by omega)
  have hi' := hC hi
  have hk : ∃ k ∈ A, D/2 ≤ ‖k-i‖ := by
    have hu : D ≤ ‖a-i‖ + ‖b-i‖ := by
      simpa only [sub_sub_sub_cancel_right,D] using norm_sub_le (a-i) (b-i)
    rcases le_total ‖a-i‖ ‖b-i‖ with h|h
    · exact ⟨b,hb,by linarith only [hu,h]⟩
    exact ⟨a,ha',by linarith only [hu,h]⟩
  obtain ⟨k,hk,hki⟩ := hk
  have hne : i ≠ k := by
    intro heq
    rw [heq,sub_self,norm_zero] at hki
    linarith only [hd,hki]
  refine ⟨D/64,i,k,C.erase i,by positivity,hi',hk,hne,
    fun u hu v hv => by linarith only [hs u hu v hv],by linarith only [hki],
    (erase_subset _ _).trans hC,?_,by rw [card_erase_add_one hi]; exact hc'⟩
  intro j hj
  obtain ⟨hne',hj⟩ := mem_erase.mp hj
  obtain ⟨h1,h2⟩ := Prod.mk.inj (he i hi j hj)
  have ht : ‖i-j‖ ≤ D/64 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [RCLike.norm_sq_eq_def,map_sub,map_sub]
    have hr' := sq_le_sq.mpr ((hre i hi' j (hC hj) h1).trans (le_abs_self _))
    have hi'' := sq_le_sq.mpr ((him i hi' j (hC hj) h2).trans (le_abs_self _))
    linarith only [hr',hi'',sq_nonneg D]
  refine ⟨hne',?_,ht⟩
  rintro rfl
  rw [norm_sub_rev] at hki
  linarith only [hki,ht,hd]

#print axioms boxes
end
end GrowthGrid
