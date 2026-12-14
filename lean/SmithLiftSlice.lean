import SmithLiftMerge

/-! Positive weights force each individual flattening to have full
rank. A forbidden dependence can be made the cheapest row of an
adapted change of basis, which would then have zero marginal. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset Matrix
noncomputable section

variable {K L E I D : Type} [Field K] [Fintype D] [DecidableEq D]

theorem probe_row (q : Law D) (v : D → K) (hv : v ≠ 0) :
    ∃ (M : Matrix D D K) (i : D), Adapted q M ∧ M i = v := by
  classical
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  obtain ⟨i,hi,hmin⟩ := exists_min_image (univ.filter (fun k => v k ≠ 0)) q.w
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let M := (1 : Matrix D D K).updateRow i v
  have he : M i = v := by ext; simp [M]
  refine ⟨M,i,⟨?_,?_⟩,he⟩
  · have hh : ∑ k, v k • (1 : Matrix D D K) k = v := by
      ext k
      simp [Finset.sum_apply,one_apply]
    have h := det_updateRow_sum (1 : Matrix D D K) i v
    rw [hh,det_one,smul_eq_mul,mul_one] at h
    exact h.trans_ne (mem_filter.mp hi).2
  intro k b hh
  by_cases hk : k = i
  · subst k
    rw [he] at hh
    exact hmin b (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have he' : k = b := by
    by_contra hb
    exact hh (by simp [M,hk,one_apply,hb])
  rw [he']

theorem passive_basis [Fintype I] (c : I → D → K)
    (h : ∀ v : D → K, v ≠ 0 → ∃ j, ∑ i, c j i * v i ≠ 0) (x : D) :
    ∃ w, ∀ i, lin c w i = if x = i then 1 else 0 := by
  classical
  let v : D → K := fun i => if x = i then 1 else 0
  let S := Submodule.span K (Set.range c)
  have hm : v ∈ S := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S v).mp
    intro H hH
    by_contra he
    let u : D → K := fun y => H (fun i => if y = i then 1 else 0)
    have hu : u ≠ 0 := fun h' => he (congrFun h' x)
    obtain ⟨j,hj⟩ := h u hu
    have hc : ∑ y, c j y • (fun i => if y = i then (1:K) else 0) = c j := by
      ext i
      simp [Finset.sum_apply]
    have hg := congrArg H hc
    simp only [map_sum,map_smul,smul_eq_mul] at hg
    exact hj (hg.trans ((Submodule.mem_dualAnnihilator _).mp hH _
      (Submodule.subset_span (Set.mem_range_self j))))
  obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
  exact ⟨w,fun i => by simpa only [lin,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hw i⟩

variable [Fintype L] [DecidableEq L] [Fintype E] {A : L → Type}
    [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {t : Chart E A} {c : I → E → K} {p : ∀ l, Law (A l)}

theorem full_slice (o : L) (hp : ∀ i, 0 < (p o).w i) (h : Balanced t c p)
    (v : A o → K) (hv : v ≠ 0) :
    ∃ (j : I) (x : ∀ l, A l), ∑ e, c j e * (v (t.ix o e) *
      ∏ l ∈ univ.erase o, (1 : Matrix (A l) (A l) K) (x l) (t.ix l e)) ≠ 0 := by
  classical
  obtain ⟨M,i,hm,hi⟩ := probe_row (p o) v hv
  let N := Function.update (fun l => (1 : Matrix (A l) (A l) K)) o M
  have hn (l : L) : Adapted (p l) (N l) := by
    by_cases hl : l = o
    · subst l; simpa [N] using hm
    simp only [N,Function.update_of_ne hl]
    refine ⟨by simp,fun i j h => ?_⟩
    by_cases he : i = j
    · rw [he]
    exact absurd (one_apply_ne he) h
  obtain ⟨w,hw,ha⟩ := h N hn
  have hpos : 0 < (w.map (fun x => x o)).w i := by rw [hw]; exact hp i
  unfold Law.map at hpos
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  split at hx
  · rename_i hxi
    obtain ⟨j,hj⟩ := active.mp (ha x (lt_of_le_of_ne (w.nn x) (Ne.symm hx)))
    refine ⟨j,x,Eq.trans_ne ?_ hj⟩
    refine sum_congr rfl fun e _ => congrArg (c j e * ·) ?_
    change x o = i at hxi
    rw [← mul_prod_erase _ _ (mem_univ o),hxi]
    refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun l hl => ?_)
    · simp [N,hi]
    simp [N,(mem_erase.mp hl).1]
  · contradiction

#print axioms passive_basis
#print axioms full_slice
end
end SmithMixed.Flag.Joint.Highest
