import SmithBiasedPencil

/-! A balanced passive family with a full first minor and an invertible
high slice. A W-shaped pencil uses an extra term from the family. -/
namespace SmithMixed.Flag.Joint.Biased
open Price Matrix Finset Bridge
noncomputable section

open Branch Rank
variable {K E I : Type} [Field K] [Fintype E]
    {t : Chart E (fun _ : Arm => Bit)} {c : I → E → K}
    {p : Arm → Law Bit}
variable {F J : Type} [Fintype F] [Fintype I] {B : Arm → Type}
    [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}

omit [Fintype I] in
theorem top (hp : Skew p) {G : Arm → Mat K} (hc : Carries (Joint.union t c G) p) :
    (∃ i, post t c G i ![0,1,1] ≠ 0) ∨ (∃ i, post t c G i ![1,1,1] ≠ 0) ∨
      (∃ i, post t c G i ![0,1,0] ≠ 0) ∨ ∃ i, post t c G i ![0,0,1] ≠ 0 := by
  classical
  by_contra! h
  have hh := hc.test (fun l i => -degree l i) 0 (by
    intro x hx
    obtain ⟨i,hi⟩ := (show ∃ i, post t c G i x ≠ 0 from active.mp hx)
    have he := eta x
    have hu : post t c G i ![x 0,x 1,x 2] ≠ 0 := by rwa [he]
    simp [degree,Arm,Fin.sum_univ_succ]
    generalize x 0 = a, x 1 = b, x 2 = k at hu ⊢
    obtain ⟨h0,h1,h2,h3⟩ := h
    fin_cases a <;> fin_cases b <;> fin_cases k <;> norm_num at hu ⊢
    all_goals first | exact (hu (h0 i)).elim | exact (hu (h1 i)).elim |
      exact (hu (h2 i)).elim | exact (hu (h3 i)).elim)
  have hw : ∀ i : Arm → ℝ, ∑ l : Arm, i l = i 0 + (i 1 + (i 2 + 0)) := by
    intro i; simp [Arm,Fin.sum_univ_succ]
  rw [hw,hp.left,hp.right] at hh
  norm_num [fair,uniform,Law.mean,degree,Bit,Fin.sum_univ_succ] at hh
  linarith [hp.low,total p]



set_option maxHeartbeats 600000 in
theorem rich [IsAlgClosed K] (hp : Skew p) (ht : Balanced t c p)
    (w : I → K) (hd : (row t (blend c w) 1).det ≠ 0) (hr : Rich t (blend c w) 0)
    (hs : Balanced s d q) :
    Balanced (t.prod s) (times c d) (paired p q) := by
  classical
  obtain ⟨G,hg,ha,h0,H⟩ := normal hp _ hd hr
  rcases H with ⟨hn,h1,h2⟩|⟨hi,hh⟩
  · let A := act t (blend c w) G
    have hex (x) (hx : MaximalAt cube A degree x) : Exposed cube (post t c G) degree x :=
      ⟨w, by rw [computed]; exact hx⟩
    have he (x : Label) (hx : A x ≠ 0) :
        x = ![0,0,0] ∨ x = ![1,0,0] ∨ x = ![1,1,0] ∨ x = ![1,0,1] := by
      have hu := ha x hx
      have hv : x 0 = 1 → x 1 = 1 → x 2 = 1 → False :=
        fun h1 h2 h3 => hx (by
          rw [same h1 h2 h3,← eta (corner 1)]
          exact hn)
      rw [← eta x]
      generalize x 0 = a, x 1 = b, x 2 = k at hu hv ⊢
      clear * - hu hv
      fin_cases a <;> fin_cases b <;> fin_cases k <;> simp_all
    have e0 : Exposed cube (post t c G) degree ![0,0,0] := by
      refine hex _ ⟨h0,fun y hy ho => ?_⟩
      have hf := (above _ _ ho).1
      change y 0 ≤ (0:Bit) at hf
      have h : y 0 = 0 := le_antisymm hf (Fin.zero_le _)
      exact (same h (ha y hy h).1 (ha y hy h).2).trans (eta (corner 0)).symm
    have e1 : Exposed cube (post t c G) degree ![1,0,1] := by
      refine hex _ ⟨h2,fun y hy ho => ?_⟩
      have h := (above _ _ ho).2.2
      rcases he _ hy with rfl|rfl|rfl|rfl <;> first | rfl | exact (((by decide) : ¬ _) h).elim
    have e2 : Exposed cube (post t c G) degree ![1,1,0] := by
      refine hex _ ⟨h1,fun y hy ho => ?_⟩
      have h := (above _ _ ho).2.1
      rcases he _ hy with rfl|rfl|rfl|rfl <;> first | rfl | exact (((by decide) : ¬ _) h).elim
    let T (x : Label) : K := if Exposed cube (post t c G) degree x then 1 else 0
    have hc : Carries T p := by
      apply carries_iff.mpr
      intro z b hb
      have H (x) (hx : Exposed cube (post t c G) degree x) := hb x (by simp [T,hx])
      refine interpolate hp (finish (top hp (ht G hg)) e0 e1 e2 z b H) ?_
      have he1 := H _ e1
      have he2 := H _ e2
      simp [fair,uniform,Law.mean,Arm,Bit,Fin.sum_univ_succ] at he1 he2 ⊢
      linarith
    obtain ⟨u,hu,hx⟩ := hc
    refine move G hg (exposed_product (t := cube) (u := u) hu inj ?_ hs)
    intro x h
    simpa [T] using hx x h
  have hz : act t (blend c w) G ![0,1,1] = 0 := by
    by_contra hn
    exact (by decide : (1:Bit) ≠ 0) (ha _ hn rfl).1
  exact pick (w := w) (move G hg (diagonal hp h0 hz hi hh hs))

#print axioms rich
end
end SmithMixed.Flag.Joint.Biased
