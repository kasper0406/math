import SmithAllValues

/-! All physical tensors have presentations on a connected incidence map.
Equality of a label across every bond forces it to be constant globally. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)

open SmithReductionSpectrum

/-- The cut definition of connectedness together with a separating cut at
every edge. An isolated single vertex is permitted. -/
structure TreeIncidence : Prop where
  inhabited : Nonempty V
  connected : ∀ f : V → Bool, (∀ e, f (owner (e,false)) = f (owner (e,true))) →
    ∀ x y, f x = f y
  cuts : HasCuts owner

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem TreeIncidence.constant (h : TreeIncidence owner) {I : Type} (f : V → I)
    (hf : ∀ e, f (owner (e,false)) = f (owner (e,true))) (x y : V) :
    f x = f y := by
  classical
  have he := h.connected (fun z => decide (f z = f y))
    (fun e => by rw [hf e]) x y
  simpa using he

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem TreeIncidence.unique (h : TreeIncidence owner) {d f : V → Bool} {e : E}
    (hd : Separates owner e d) (hf : Separates owner e f) : d = f := by
  let g := fun x => decide (d x = f x)
  have he : ∀ j, g (owner (j,false)) = g (owner (j,true)) := by
    intro j
    by_cases hj : j = e
    · subst j
      have hu : d (owner (e,true)) = false := by simpa using hd.right
      have hw : f (owner (e,true)) = false := by simpa using hf.right
      simp [g,hd.left,hf.left,hu,hw]
    · simp [g,hd.other j hj,hf.other j hj]
  funext x
  simpa [g,hd.left,hf.left] using h.connected g he x (owner (e,false))

variable {m : ℕ} (a : ∀ x, Fin m → Q x → K)

def copies : Tables K owner (fun _ => m) Q := fun x z =>
  ∑ j : Fin m, if z.2 = (fun _ => j) then a x j z.1 else 0

omit [∀ x, Fintype (Q x)] in
theorem evaluate_copies (h : TreeIncidence owner) (q : ∀ x, Q x) :
    evaluate owner (fun _ => m) (copies owner a) (fun _ => 1) q =
      ∑ j : Fin m, ∏ x, a x j (q x) := by
  let r : E → ℕ := fun _ => m
  let edge (σ : Label r) := ∏ e, (1 : Matrix (Fin m) (Fin m) K) (σ (e,false)) (σ (e,true))
  let g (j : V → Fin m) (σ : Label r) :=
    ∏ x, if (fun k : Ends owner x => σ k.val) = (fun _ => j x) then a x (j x) (q x) else 0
  have expand (σ : Label r) :
      (∏ x, copies owner a x (q x,fun k => σ k.val)) = ∑ j, g j σ := by
    unfold copies g
    rw [Fintype.prod_sum]
  have pin (j : V → Fin m) :
      (∑ σ, g j σ * edge σ) = (∏ x, a x (j x) (q x)) * edge (fun k => j (owner k)) := by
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
  change (∑ σ : Label r, (∏ x, copies owner a x (q x,fun k => σ k.val)) * edge σ) = _
  simp_rw [expand,sum_mul]
  rw [sum_comm]
  simp_rw [pin]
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

variable (F : (∀ x, Q x) → K)

open scoped Classical in
def indicator (x₀ x : V) (i : Fin (Fintype.card (∀ x,Q x))) (q : Q x) :=
  if samples Q i x = q then (if x₀ = x then F (samples Q i) else 1) else 0

theorem TreeIncidence.evaluate_indicator (h : TreeIncidence owner) (x₀ : V) :
    evaluate owner (fun _ => Fintype.card (∀ x,Q x))
      (copies owner (indicator F x₀)) (fun _ => 1) = F := by
  classical
  let a := indicator F x₀
  funext y
  rw [evaluate_copies owner a h]
  let i := (samples Q).symm y
  have he : samples Q i = y := (samples Q).apply_symm_apply _
  rw [sum_eq_single i]
  · simp only [a,indicator,he,ite_true]
    exact Fintype.prod_ite_eq x₀ (fun _ => F y)
  · intro j _ hj
    have hu : samples Q j ≠ y := fun h' => hj ((samples Q).injective (h'.trans he.symm))
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hu
    exact prod_eq_zero (mem_univ x) (by simp [a,indicator,hx])
  · simp

theorem TreeIncidence.realize (h : TreeIncidence owner) :
    ∃ (s : E → ℕ) (S : Tables K owner s Q) (N : Bonds K s), evaluate owner s S N = F := by
  obtain ⟨x₀⟩ := h.inhabited
  exact ⟨_,_,_,h.evaluate_indicator owner F x₀⟩

include v in
theorem TreeIncidence.minimal (h : TreeIncidence owner) (i : ∀ x,Q x) (hi : F i ≠ 0) :
    ∃ (s : E → ℕ) (S : Tables K owner s Q) (N : Bonds K s),
      evaluate owner s S N = F ∧ FullCuts owner s S N := by
  choose D hd using h.cuts
  obtain ⟨s,S,N,hs⟩ := h.realize owner F
  obtain ⟨U,B,he,hf,-⟩ := compress v owner s S N D hd i (by rw [hs]; exact hi)
  exact ⟨_,U,B,he.trans hs,hf⟩

end
end SmithGauge
