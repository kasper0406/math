import SmithBiasedComplete

/-! Collapse a general chart to the binary grid before the mixed test. -/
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
theorem collapse (M : Arm → Mat K) (j : I) (x : Label) :
    act cube (post t c (fun _ => 1) j) M x = act t (c j) M x := by
  simp only [post,act,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single (fun l => t.ix l e)]
  · simp [cube,grid]
  · intro y _ hne
    obtain ⟨l,hl⟩ := Function.ne_iff.mp hne
    rw [prod_eq_zero (mem_univ l) (by exact Matrix.one_apply_ne hl),mul_zero,zero_mul]
  simp

theorem chart [IsAlgClosed K] (hp : Skew p) (ht : Balanced t c p) (hs : Balanced s d q) :
    Balanced (t.prod s) (times c d) (paired p q) := by
  apply move (fun _ => 1) (hp.adapt _ (by simp) (by simp))
  refine binary_all hp ?_ hs
  intro M hm
  have he : union cube (post t c (fun _ => 1)) M = union t c M := by
    funext x
    have hh : (fun j => act cube (post t c (fun _ => 1) j) M x) =
        (fun j => act t (c j) M x) := funext fun j => collapse M j x
    unfold union
    congr 1
    exact propext (exists_congr fun j => not_congr (iff_of_eq (congrArg (· = 0) (congrFun hh j))))
  rw [he]
  exact ht M hm

theorem either_law [IsAlgClosed K] (hp : p = fair ∨ Skew p) (ht : Balanced t c p)
    (hs : Balanced s d q) :
    Balanced (t.prod s) (times c d) (paired p q) := by
  rcases hp with he|hs'
  · subst p
    exact mixed ht hs
  exact chart hs' ht hs

#print axioms either_law
#print axioms collapse
#print axioms chart
end
end SmithMixed.Flag.Joint.Biased
