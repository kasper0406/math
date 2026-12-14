import SmithOverlapResidue

/-! The nilpotent filtration of the grouped residue form is detected
by a mixed binary change of coordinates at every central bond. -/
namespace SmithGauge.InseparableStar
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0)

abbrev double := Width own dim none
abbrev pack : J ≃ Fin (2*2) := finProdFinEquiv

def matrix (s : Residue v) : Matrix (Fin (2*2)) (Fin (2*2)) (Residue v) :=
  (shear s).submatrix pack.symm pack.symm

variable [CharP (Residue v) 2]

theorem det (s : Residue v) : (matrix v s).det ≠ 0 :=
  (det_submatrix_equiv_self pack.symm (shear s)).trans_ne (shear_det s)

def gauge (s : Residue v) : Gauge (Residue v) (2*2) :=
  ⟨matrix v s,(matrix v s)⁻¹,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det v s)),
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det v s))⟩

theorem packed (s : Residue v) (i j : J) :
    (gauge v s).val (pack i) (pack j) = shear s i j := by
  simp only [gauge,matrix,submatrix_apply,Equiv.symm_apply_apply]

theorem square_act (s : Residue v) (a : D × D) (x : Ends own none → J) :
    act (fun _ => gauge v s) (joinTable double double (tables s none) (tables s none))
      (a,fun i => pack (x i)) = square s (fun l => x (middle l)) := by
  rw [← paired_act v (r := double) (s := double) (T := tables s none) (U := tables s none)
    (fun _ => gauge v s) a x]
  unfold square SmithMixed.act
  simp only [siteFamily,tables,center,sum_mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_eq_single (loc e,loc f)]
  · simp only [ite_true,Price.Chart.prod,siteChart,pairedMove,submatrix_apply]
    rw [← Equiv.prod_comp middle]
    refine congrArg ((amps s e * amps s f) * ·) ?_
    exact prod_congr rfl fun l _ => packed v s (x (middle l)) (form.ix l e,form.ix l f)
  · intro j _ hj
    by_cases h : loc e = j.1
    · have h' : loc f ≠ j.2 := fun he => hj (Prod.ext h.symm he.symm)
      simp [h']
    simp [h]
  simp

theorem fails (s : Residue v) :
    ¬ Balanced v (joinTable double double (tables s none) (tables s none))
      (fun _ => joinLaw (uniform D) (uniform D)) := by
  intro h
  let p := joinLaw (uniform D) (uniform D)
  have he (i j) : p.w i = p.w j := by
    obtain ⟨i,rfl⟩ := pack.surjective i
    obtain ⟨j,rfl⟩ := pack.surjective j
    rw [pack,joinLaw_apply,joinLaw_apply]
    rfl
  let z := fun i => -(score (pack.symm i))
  have hs : ∑ _ : Ends own none, p.mean z ≤ -2 := by
    refine h (fun _ => gauge v s) (fun _ => ⟨det v s,fun i j _ => (he i j).le⟩)
      (fun _ => z) _ ?_
    intro x hx
    let y := fun i => pack.symm (x.2 i)
    have hxy : square s (fun l => y (middle l)) ≠ 0 := by
      rw [← square_act v s x.1 y]
      simpa only [y,Equiv.apply_symm_apply] using hx
    rw [← Equiv.sum_comp middle]
    simp only [z,sum_neg_distrib,neg_le_neg_iff]
    exact degree _ _ hxy
  rw [← Equiv.sum_comp middle] at hs
  simp only [p,z,joinLaw,Price.Law.mean_map,pack,Equiv.symm_apply_apply] at hs
  norm_num [L,Fin.sum_univ_succ,Price.Law.prod,
    Fintype.sum_prod_type,Price.Law.mean,uniform,D,score] at hs

#print axioms fails
end
end SmithGauge.InseparableStar
