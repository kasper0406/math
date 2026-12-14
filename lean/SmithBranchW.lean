import SmithBranchProduct

/-! A passive W combination can be completed in two different ways.
The extra term either complements a W term or completes the four
vertices of one parity class. No hyperdeterminant is used. -/
namespace SmithMixed.Flag.Joint.Branch
open Price Matrix Finset
open scoped Kronecker
noncomputable section

open Rank
variable {K E I : Type} [Field K] [Fintype E]
    {t : Chart E (fun _ : Arm => Bit)} {c : I → E → K}
variable {F J : Type} [Fintype F] [Fintype I] {B : Arm → Type}
    [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}

theorem above (x y : Label) (ho : ∀ i, degree i (x i) ≤ degree i (y i)) :
    y 0 ≤ x 0 ∧ x 1 ≤ y 1 ∧ x 2 ≤ y 2 := by
  have ha := ho 0
  have hb := ho 1
  have hc := ho 2
  simp [degree] at ha hb hc
  exact ⟨ha,hb,hc⟩

theorem maximal {T : Label → K} {x : Label} (hx : T x ≠ 0)
    (ht : ∀ i j k : Bit, T ![i,j,k] ≠ 0 → i ≤ x 0 → x 1 ≤ j → x 2 ≤ k →
      ![i,j,k] = x) : MaximalAt cube T degree x := by
  refine ⟨hx,fun y hy ho => ?_⟩
  have h := above _ _ ho
  exact (eta y).symm.trans (ht _ _ _ (by rwa [eta]) h.1 h.2.1 h.2.2)

variable {C : I → Label → K}

open scoped Classical in
theorem crown (hc : Carries (fun x => if ∃ j, C j x ≠ 0 then (1:K) else 0) fair) :
    (∃ i, C i ![0,1,1] ≠ 0) ∨ (∃ i, C i ![1,1,1] ≠ 0) ∨
      (∃ i, C i ![0,1,0] ≠ 0) ∨ ∃ i, C i ![0,0,1] ≠ 0 := by
  classical
  by_contra! h
  have hh := hc.test (fun l i => -degree l i) 0 (by
    intro x hx
    obtain ⟨i,hi⟩ := (show ∃ i, C i x ≠ 0 from by simpa using hx)
    have he := eta x
    have hu : C i ![x 0,x 1,x 2] ≠ 0 := by rwa [he]
    simp [degree,Arm,Fin.sum_univ_succ]
    generalize x 0 = a, x 1 = b, x 2 = k at hu ⊢
    obtain ⟨h0,h1,h2,h3⟩ := h
    fin_cases a <;> fin_cases b <;> fin_cases k <;> norm_num at hu ⊢
    all_goals first | exact (hu (h0 i)).elim | exact (hu (h1 i)).elim |
      exact (hu (h2 i)).elim | exact (hu (h3 i)).elim)
  norm_num [fair,uniform,Law.mean,degree,Arm,Bit,Fin.sum_univ_succ] at hh

theorem finish (h : (∃ i, C i ![0,1,1] ≠ 0) ∨ (∃ i, C i ![1,1,1] ≠ 0) ∨
      (∃ i, C i ![0,1,0] ≠ 0) ∨ ∃ i, C i ![0,0,1] ≠ 0)
    (h0 : Exposed cube C degree ![0,0,0]) (h1 : Exposed cube C degree ![1,0,1])
    (h2 : Exposed cube C degree ![1,1,0]) : Good C degree := by
  intro z b hb
  have a0 := hb _ h0
  have a1 := hb _ h1
  have a2 := hb _ h2
  simp [fair,uniform,Law.mean,Arm,Bit,Fin.sum_univ_succ] at a0 a1 a2 ⊢
  by_cases hu : ∃ i, C i ![0,1,1] ≠ 0
  · obtain ⟨i,hi⟩ := hu
    have hm : MaximalAt cube (C i) degree ![0,1,1] := by
      refine maximal hi ?_
      intro j k l _ ha he hf
      norm_num at ha he hf
      have hk : k = 1 := by unfold Bit at *; omega
      have hl : l = 1 := by unfold Bit at *; omega
      rw [ha,hk,hl]
    have a3 := hb _ (by_label hm)
    simp [Arm,Fin.sum_univ_succ] at a3
    linarith
  rcases h with hh|⟨i,hi⟩|⟨i,hi⟩|⟨i,hi⟩
  · exact (hu hh).elim
  all_goals
    have hh := hb _ (by_label (i := i) (maximal hi (by
      intro j k l hn ha he hf
      fin_cases j <;> fin_cases k <;> fin_cases l <;>
        first | rfl | exact (hu ⟨i,hn⟩).elim | exact (((by decide) : ¬ _) ha).elim | exact (((by decide) : ¬ _) he).elim | exact (((by decide) : ¬ _) hf).elim)))
    simp [Arm,Fin.sum_univ_succ] at hh
    linarith

#print axioms crown
#print axioms finish
end
end SmithMixed.Flag.Joint.Branch
