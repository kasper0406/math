import SmithOverlapStar

/-! Exact star contraction and nonzero two-by-two minors on each cut. -/
namespace SmithGauge.InseparableStar
open Matrix Finset SmithMixed.Flag.Inseparable SmithMixed.Rank
open scoped NNReal
noncomputable section

variable {K : Type} [Field K]

def plane (i : D) : V → D := fun x => if x = some 0 then i else 0

def sample (e : L) (i : D) : V → D :=
  fun x => if x = some (if e = 0 then 1 else 0) then i else 0

theorem nz (s : K) : funVal s (plane 1) ≠ 0 := by
  simp [explicit,direct,plane]

theorem minor (s : K) (e : L) :
    (Matrix.of fun i j : D => funVal s (splice (side e) (sample e i) (fun _ => j))).det ≠ 0 := by
  fin_cases e <;> simp [det_fin_two,explicit,direct,splice,side,sample]

abbrev edges (K : Type) [Field K] := diagBonds dim (fun _ _ => (1 : K))

theorem value (s : K) :
    evaluate own dim (tables s) (edges K) = funVal s := by
  funext x
  let τ : Label dim := fun h => x (some h.1)
  have he (σ : Label dim) : (∏ i : V, tables s i (x i,fun h => σ h.val)) =
      center s (fun h => σ h.val) * ∏ e : L, (if x (some e) = σ (e,true) then (1:K) else 0) := by
    rw [Fintype.prod_option]
    rfl
  unfold evaluate
  rw [sum_eq_single τ]
  · rw [he]
    change center s (fun i => x (some (middle.symm i))) * _ * _ = _
    rw [center_val]
    simp [τ,edges,diagBonds]
  · intro σ _ hn
    rw [he]
    by_contra ht
    obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp ht
    have hh := prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hl).2
    have hc := prod_ne_zero_iff.mp hr
    apply hn
    funext h
    rcases h with ⟨e,b⟩
    have h₁ : x (some e) = σ (e,true) := by
      by_contra hk
      exact hh e (mem_univ _) (by simp [hk])
    have h₂ : σ (e,false) = σ (e,true) := by
      by_contra hk
      exact hc e (mem_univ _) (by simp [edges,diagBonds,hk])
    cases b
    · exact h₂.trans h₁.symm
    exact h₁.symm
  simp

theorem cuts (s : K) : FullCuts own dim (tables s) (edges K) := by
  intro e
  refine ⟨side e,sep e,sample e,(fun j _ => j),?_⟩
  rw [value]
  exact minor s e

#print axioms cuts
end
end SmithGauge.InseparableStar
