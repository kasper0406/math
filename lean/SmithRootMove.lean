import SmithRootCertificate

/-! A diagonal move at the center realizes the desired Gibbs laws.
The W support has exactly one excitation per word. -/
namespace SmithGauge.InseparableStar.Root
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section

variable {K : Type} [Field K] (v : Valuation K ℝ≥0)
    {a : L → ℝ} {r : ℝ} (h : Fit a r)

def weights (t : Kˣ) (j : D) : Kˣ := if j = 0 then 1 else t⁻¹
def steps (t : Kˣ) : Moves K dim := fun i => if i.2 then 1 else scale (weights t)
def factor (t : Kˣ) (i : V) : K := if i = none then (t:K)⁻¹ else 1

theorem edges_move (t : Kˣ) : moveBonds dim (edges K) (steps t) = diagBonds dim (ratio t) := by
  funext e
  change (diagonal (fun j => (((weights t j)⁻¹ : Kˣ) : K)))ᵀ * diagonal (fun _ => (1:K)) * 1 = _
  rw [diagonal_transpose,diagonal_one,Matrix.mul_one,Matrix.mul_one]
  refine congrArg diagonal (funext fun j => ?_)
  fin_cases j <;> simp [weights,ratio]

theorem table_move (t : Kˣ) :
    move own dim (tables (0:K)) (steps t) =
      fun x j => factor t x * tables (0:K) x j := by
  funext x j
  cases x with
  | none =>
    have he (k : Ends own none) : steps t k.val = scale (weights t) := by
      obtain ⟨i,rfl⟩ := middle.surjective k
      rfl
    unfold move
    simp only [he]
    rw [act_scale]
    by_cases hz : tables (0:K) none j = 0
    · simp [hz]
    obtain ⟨l,hl⟩ := supported j.2 hz
    rw [← Equiv.prod_comp middle,prod_eq_single l]
    · change (SmithGauge.coeff (weights t) (j.2 (middle l))) * _ = _
      rw [hl]
      simp [SmithGauge.coeff,weights,word,factor]
    · intro i _ hi
      change SmithGauge.coeff (weights t) (j.2 (middle i)) = _
      rw [hl]
      simp [weights,word,hi,SmithGauge.coeff]
    simp
  | some e =>
    have he (k : Ends own (some e)) : steps t k.val = 1 := by rw [tip_eq k]; rfl
    simp only [move,he,act_one]
    simp [factor]

theorem normalized (t : Kˣ) (ht : (v (t:K) : ℝ) = r) :
    Prepared v own dim a (tables (0:K)) (edges K) (steps t)
      (tables (0:v.valuationSubring)) (ratio t) (prob h) := by
  have hc := ready v h t ht
  refine ⟨hc.perfect,hc.unit,hc.law,steps t,factor t,fun x => ?_,edges_move t,?_,rfl⟩
  · unfold factor; split
    · exact inv_ne_zero t.ne_zero
    exact one_ne_zero
  rw [cast,table_move]
  rfl

theorem star_cost (t : Kˣ) (ht : (v (t:K) : ℝ) = r) :
    cost v own dim a (tables (0:K)) (edges K) (steps t) = objective a r := by
  have hx (x : V) : vertex v (move own dim (tables (0:K)) (steps t) x) =
      Real.log (v (factor t x)) := by
    have hu := unit v 0 x
    have hn : ∃ i, ambient v own dim (tables (0:v.valuationSubring)) x i ≠ 0 := by
      obtain ⟨i,hi⟩ := hu
      exact ⟨i,v.ne_zero_iff.mp (by change v (_:K) ≠ 0; exact hi.trans_ne one_ne_zero)⟩
    have hh : factor t x ≠ 0 := by
      unfold factor; split
      · exact inv_ne_zero t.ne_zero
      exact one_ne_zero
    have he := scalar_vertex v _ hn _ hh (fun _ => 1)
    have hz : vertex v (ambient v own dim (tables (0:v.valuationSubring)) x) = 0 := unit_vertex v _ hu
    rw [act_one,act_one,hz,add_zero] at he
    rw [cast] at he
    rw [table_move]
    exact he
  have hm (i : L) : logCost v (a i) (pair (edges K i) (steps t (i,false)) (steps t (i,true))) =
      Real.log (1 + r ^ a i) / a i := by
    change logCost v (a i) (moveBonds dim (edges K) (steps t) i) = _
    rw [edges_move,diagBonds,logCost,SmithReductionSpectrum.power_presented v _ _ _
      (SmithIdeal.diagonal_presents v (ratio t i))]
    simp [ratio,D,Fin.sum_univ_succ,ht]
  simp only [cost,hx,hm,objective]
  rw [Fintype.sum_option]
  simp [factor,ht]

#print axioms normalized
#print axioms star_cost
end
end SmithGauge.InseparableStar.Root
