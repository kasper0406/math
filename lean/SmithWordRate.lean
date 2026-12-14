import SmithWordBatch

/-! Any bounded number of unused slots is asymptotically harmless.
Fix the desired exponential rate, first enlarge the batch and then let
the number of copies grow. -/
namespace SmithMixed.Flag.Joint.BlockWord
open Price Finset Filter Topology
noncomputable section

variable {D C Y : Type} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
    [Fintype D] [DecidableEq D] {d : ℕ} {v : Y → D} {col : Y → C} {q : Law D}

theorem large_batch (d A : ℕ) (ha : 0 < A) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ h : ℕ, 0 < h ∧ (((h*A : ℕ) : ℝ)+1)^d * s^(h*A) ≤ 1 := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one d hs.le hs'
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hs))
  let h := N+1
  have hh : N ≤ h*A+1 := le_trans (Nat.le_succ N)
    (le_trans (Nat.le_mul_of_pos_right _ ha) (Nat.le_succ _))
  have he := hN _ hh
  change (((h*A+1 : ℕ) : ℝ))^d * s^(h*A+1) < s at he
  rw [Nat.cast_add,Nat.cast_one,pow_succ,← mul_assoc] at he
  exact ⟨h,Nat.succ_pos _,le_of_mul_le_mul_right (he.le.trans_eq (one_mul s).symm) hs⟩

omit [Fintype C] [DecidableEq C] in
theorem Pattern.good (P : Pattern q v col d) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ h : ℕ, 0 < h ∧
      s^(Fintype.card (Fin h × Y)) ≤ prob q (fun a : Fin h × Y => v a.2) := by
  obtain ⟨h,hh,hm⟩ := large_batch (Fintype.card D) (Fintype.card Y) P.pos hs hs'
  have he := exact_mass q (fun a : Fin h × Y => v a.2) (P.scaled hh).freq
  refine ⟨h,hh,le_of_mul_le_mul_left (le_trans ?_ he) (by positivity)⟩
  rw [Fintype.card_prod,Fintype.card_fin]
  exact hm

omit [DecidableEq D] in
theorem lower (hp : ∀ i, 0 < q.w i) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ i, c ≤ q.w i := by
  let S := insert (1:ℝ) (univ.image q.w)
  have ho : (1:ℝ) ∈ S := mem_insert_self _ _
  refine ⟨S.min' ⟨1,ho⟩,?_,min'_le _ _ ho,
    fun i => min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))⟩
  rcases mem_insert.mp (S.min'_mem ⟨1,ho⟩) with he | he
  · rw [he]; exact zero_lt_one
  obtain ⟨i,_,hi⟩ := mem_image.mp he
  rw [← hi]; exact hp i

theorem trim {n u m h d B : ℕ} (hm : 0 < m) (hh : 0 < h)
    (hl : d * h * m + B ≤ n) (hu : n ≤ u*m + B) :
    ∃ k, (k+d)*h ≤ u ∧ n ≤ k*(h*m) + ((d+1)*h*m + B) := by
  have hd : d*h ≤ u := Nat.le_of_mul_le_mul_right
    (Nat.le_of_add_le_add_right (hl.trans hu)) hm
  have hd' : d ≤ u / h := (Nat.le_div_iff_mul_le hh).mpr hd
  let k := u/h - d
  have he : k+d = u/h := Nat.sub_add_cancel hd'
  refine ⟨k,by rw [he]; exact Nat.div_mul_le_self _ _,hu.trans ?_⟩
  have hl' : u ≤ (k+d+1)*h := by
    rw [he]
    exact (Nat.lt_mul_div_succ u hh).le.trans_eq (Nat.mul_comm _ _)
  have hf := Nat.mul_le_mul_right m hl'
  apply le_trans (Nat.add_le_add_right hf _)
  exact le_of_eq (by ring)

/-- No asymptotic assumption about the number of tableau words.
Boundedly many unused coordinates and one fixed exact pattern suffice. -/
theorem Pattern.eventually (P : Pattern q v col d) (hp : ∀ i, 0 < q.w i)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : Word n D) (G : Subgroup (Slots n)) (u : ℕ),
      HasBatches v col x G u → n ≤ u * Fintype.card Y + B →
      ∃ (m : ℕ) (τ : Fin m → Slots n), LeadingWords G x τ ∧
        r^n ≤ (m : ℝ) * (words n q).w x := by
  obtain ⟨s,hrs,hs'⟩ := exists_between hr'
  have hs := hr.trans hrs
  obtain ⟨h,hh,hprob⟩ := P.good hs hs'
  obtain ⟨c,hc,hcle,hp'⟩ := lower hp
  let B' := (d+1)*h*Fintype.card Y + B
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hr.le hs.le) ((div_lt_one hs).mpr hrs)
  filter_upwards [eventually_ge_atTop (d*h*Fintype.card Y+B),
    ht.eventually (gt_mem_nhds (pow_pos hc B'))] with n hl he
  intro x G u hb hu
  obtain ⟨k,hk,hk'⟩ := trim P.pos hh hl hu
  exact (P.scaled hh).weighed (hb.group hk) hc.le hcle hp' hs hs'.le hprob
    (B := B') (by rwa [Fintype.card_prod,Fintype.card_fin]) he.le

#print axioms large_batch
#print axioms Pattern.good
#print axioms Pattern.eventually
end
end SmithMixed.Flag.Joint.BlockWord
