import SmithTreeProduct

/-! A connected tensor network can sum many networks by sharing a label.
The physical indices are the same in all summands. -/
namespace SmithGauge.Descent
open Matrix Finset SmithReductionSpectrum
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ) {Q : V → Type} {m : ℕ}

theorem pin (h : TreeIncidence owner) (a : V → Fin m → K) (b : E → Fin m → K) :
    (∑ σ : Half E → Fin m,
      (∏ x, ∑ j : Fin m, if (fun k : Ends owner x => σ k.val) = (fun _ => j) then a x j else 0) *
        ∏ e, diagonal (b e) (σ (e,false)) (σ (e,true))) =
      ∑ j, (∏ x, a x j) * ∏ e, b e j := by
  let edge (σ : Half E → Fin m) := ∏ e, diagonal (b e) (σ (e,false)) (σ (e,true))
  let g (j : V → Fin m) (σ : Half E → Fin m) :=
    ∏ x, if (fun k : Ends owner x => σ k.val) = (fun _ => j x) then a x (j x) else 0
  have reduce (j : V → Fin m) :
      (∑ σ, g j σ * edge σ) = (∏ x, a x (j x)) * edge (fun k => j (owner k)) := by
    rw [sum_eq_single (fun k => j (owner k))]
    · congr 1
      refine prod_congr rfl fun x _ => ?_
      apply ite_eq_left
      funext k
      exact congrArg j k.property
    · intro σ _ hn
      obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
      have h' : (fun t : Ends owner (owner k) => σ t.val) ≠ (fun _ => j (owner k)) :=
        fun he => hk (congrFun he ⟨k,rfl⟩)
      unfold g
      rw [prod_eq_zero (mem_univ (owner k)) (ite_eq_right h'),zero_mul]
    · simp
  simp_rw [Fintype.prod_sum,sum_mul]
  change (∑ σ, ∑ j, g j σ * edge σ) = _
  rw [sum_comm]
  simp_rw [reduce]
  obtain ⟨x⟩ := h.inhabited
  symm
  refine Fintype.sum_of_injective (fun i : Fin m => fun _ : V => i)
    (fun _ _ h' => congrFun h' x) _ _ ?_ ?_
  · intro j hj
    have hu : ¬∀ e, j (owner (e,false)) = j (owner (e,true)) := fun he =>
      hj ⟨j x,funext fun y => h.constant owner j he x y⟩
    obtain ⟨e,he⟩ := not_forall.mp hu
    unfold edge
    apply mul_eq_zero_of_right
    exact prod_eq_zero (mem_univ e) (by simp [he])
  · intro i
    simp [edge]

variable (T : Fin m → Tables K owner r Q) (d : Fin m → ∀ e, Fin (r e) → K)

def pack : Tables K owner (fun e => r e * m) Q := fun x z =>
  let t := splitLabels (Width owner r x) (fun _ => m) z.2
  ∑ j, if t.2 = (fun _ => j) then T j x (z.1,t.1) else 0

def bunch (e : E) (i : Fin (r e * m)) : K :=
  let z := finProdFinEquiv.symm i
  d z.2 e z.1

omit [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem cross (e : E) (i k : Fin (r e)) (j l : Fin m) :
    diagonal (bunch r d e) (finProdFinEquiv (i,j)) (finProdFinEquiv (k,l)) =
      diagonal (fun t => diagonal (d t e) i k) j l := by
  simp [Matrix.diagonal_apply,bunch,Prod.ext_iff]
  split_ifs <;> simp_all

theorem unpack (h : TreeIncidence owner) (a : ∀ x,Q x) :
    evaluate owner (fun e => r e*m) (pack owner r T) (diagBonds _ (bunch r d)) a =
      ∑ j, evaluate owner r (T j) (diagBonds r (d j)) a := by
  unfold evaluate
  rw [← Equiv.sum_comp (splitLabels (fun i : Half E => r i.1) (fun _ => m)).symm,
    Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  let f (x : V) (j : Fin m) := T j x (a x,fun i => σ i.val)
  let b (e : E) (j : Fin m) := diagonal (d j e) (σ (e,false)) (σ (e,true))
  refine Eq.trans ?_ (pin owner h f b)
  refine sum_congr rfl fun τ _ => congrArg₂ (· * ·) ?_ ?_
  · refine prod_congr rfl fun x _ => ?_
    simp only [pack,splitLabels,f,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,Equiv.symm_apply_apply]
  · exact prod_congr rfl fun e _ => cross r d e _ _ _ _

#print axioms unpack
end
end SmithGauge.Descent
