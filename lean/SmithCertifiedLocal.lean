import SmithCertified
import SmithNecessaryDef

/-! A minimizing network with diagonal bonds supplies all the one-vertex
inequalities, with the two orientations expressed in common coordinates. -/
namespace SmithGauge
open Matrix Finset SmithReductionSpectrum
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0)

theorem logCost_transpose {n : ℕ} (a : ℝ) (M : Matrix (Fin n) (Fin n) K) :
    logCost v a Mᵀ = logCost v a M := by
  obtain ⟨d,h⟩ := exists_presentation v M
  have ht : Presents v Mᵀ d := by
    obtain ⟨A,B,⟨L,hL⟩,⟨R,hR⟩,rfl⟩ := h
    refine ⟨Bᵀ,Aᵀ,⟨Rᵀ,?_⟩,⟨Lᵀ,?_⟩,?_⟩
    · rw [← transpose_mul,hR,transpose_one]
    · rw [← transpose_mul,hL,transpose_one]
    · rw [transpose_mul,transpose_mul,diagonal_transpose,transpose_map,transpose_map,Matrix.mul_assoc]
  rw [logCost,logCost,power_presented v a _ _ ht,power_presented v a _ _ h]

variable (owner : Half E → V) (r : E → ℕ) (a : E → ℝ)
    {P : V → Type} [∀ x, Fintype (P x)]
    (T : Tables v.valuationSubring owner r P) (d : ∀ e, Fin (r e) → K)

omit [Fintype V] [∀ x, Fintype (P x)] in
theorem star_diagonal (x : V) (G : Moves K r) :
    star v owner r a (ambient v owner r T) (diagBonds r d) G x =
    vertex v (act (fun i : Ends owner x => G i.val) (castTable v (T x))) +
    ∑ i : Ends owner x, logCost v (a i.val.1) (diagonal (d i.val.1) * (G i.val).inv) := by
  let c (j : Half E) := logCost v (a j.1) (diagonal (d j.1) * (G j).inv)
  have he : ∑ i : Ends owner x, c i.val = ∑ j, if owner j = x then c j else 0 := by
    rw [← sum_filter,sum_subtype _ (p := fun j => owner j = x) (by simp)]
  have hleft (e : E) :
      logCost v (a e) (pair (diagonal (d e)) (G (e,false)) 1) = c (e,false) := by
    rw [← logCost_transpose]
    simp [pair,c]
  unfold star diagBonds move ambient
  rw [add_assoc,he,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,sum_add_distrib,hleft]
  simp [pair,c,add_comm]

theorem local_of_min (x : V) (hne : ∀ e, owner (e,false) ≠ owner (e,true))
    (ht : ∃ i, v (T x i : K) = 1)
    (hmin : ∀ G, cost v owner r a (ambient v owner r T) (diagBonds r d) 1 ≤
      cost v owner r a (ambient v owner r T) (diagBonds r d) G) :
    LocalMin v (T x) (fun i : Ends owner x => a i.val.1)
      (fun i => d i.val.1) := by
  intro H
  let G : Moves K r := fun j => if hj : owner j = x then H ⟨j,hj⟩ else 1
  have hg (i : Ends owner x) : G i.val = H i := by simp [G,i.property]
  have hw := sub_nonneg.mpr (hmin (mask owner r x G))
  rw [mask_diff _ _ _ _ _ _ hne,sub_nonneg,star_diagonal,star_diagonal] at hw
  have hi (n : ℕ) : (1 : Gauge K n).inv = 1 := rfl
  simpa only [Pi.one_apply,act_one,unit_vertex v _ ht,hi,Matrix.mul_one,
    zero_add,hg] using hw

end
end SmithGauge
