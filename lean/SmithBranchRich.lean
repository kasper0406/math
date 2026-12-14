import SmithBranchW

/-! A passive family with a single concise linear combination.
That combination need not itself be balanced. -/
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

def Rich (t : Chart E (fun _ : Arm => Bit)) (a : E → K) (l : Arm) :=
  ∀ G : Arm → Mat K, (∀ k, (G k).det ≠ 0) →
    ∀ i, ∃ x : Label, x l = i ∧ act t a G x ≠ 0

def blend (c : I → E → K) (w : I → K) (e : E) := ∑ i, w i * c i e

theorem computed (G : Arm → Mat K) (w : I → K) :
    (fun f => ∑ i, w i * post t c G i f) = act t (blend c w) G := by
  funext x
  simp only [act,blend,post,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem rich_product [IsAlgClosed K] (ht : Balanced t c fair)
    (w : I → K) (hr : ∀ l, Rich t (blend c w) l) (hs : Balanced s d q) :
    Balanced (t.prod s) (times c d) (paired fair q) := by
  classical
  obtain ⟨G,hg,ha⟩ := thin t (blend c w)
  let A := act t (blend c w) G
  have h0 : A (corner 0) ≠ 0 := by
    obtain ⟨x,hx,hx'⟩ := hr 0 G hg 0
    rw [← same hx (ha x hx' hx).1 (ha x hx' hx).2]
    exact hx'
  refine product G hg degree inj ?_ hs
  have hex (x) (hx : MaximalAt cube A degree x) : Exposed cube (post t c G) degree x :=
    ⟨w, by rw [computed]; exact hx⟩
  by_cases hn : A (corner 1) ≠ 0
  · exact pair_good fun i => hex _ (exposed ha ⟨h0,hn⟩ i)
  have he (x : Label) (hx : A x ≠ 0) :
      x = ![0,0,0] ∨ x = ![1,0,0] ∨ x = ![1,1,0] ∨ x = ![1,0,1] := by
    have hu := ha x hx
    have hv : x 0 = 1 → x 1 = 1 → x 2 = 1 → False :=
      fun h1 h2 h3 => hn ((same h1 h2 h3) ▸ hx)
    rw [← eta x]
    generalize x 0 = a, x 1 = b, x 2 = k at hu hv ⊢
    fin_cases a <;> fin_cases b <;> fin_cases k <;> simp_all
  have hc : Carries (fun x => if ∃ j, post t c G j x ≠ 0 then (1:K) else 0) fair := by
    obtain ⟨u,hu,hx⟩ := ht G (fun l => ⟨hg l,fun _ _ _ => le_rfl⟩)
    refine ⟨u,hu,fun x he => ?_⟩
    have hu' : ∃ j, post t c G j x ≠ 0 := active.mp (hx x he)
    simp [hu']
  refine finish (crown (C := post t c G) hc)
    (hex _ ?_) (hex _ ?_) (hex _ ?_)
  · rw [show (![0,0,0] : Label) = corner 0 from eta (corner 0)]
    refine ⟨h0,fun y hy ho => ?_⟩
    have hf := (above _ _ ho).1
    change y 0 ≤ (0:Bit) at hf
    have h : y 0 = 0 := le_antisymm hf (Fin.zero_le _)
    exact same h (ha y hy h).1 (ha y hy h).2
  · obtain ⟨x,hx,hx'⟩ := hr 2 G hg 1
    have hu : A ![1,0,1] ≠ 0 := by
      rcases he _ hx' with rfl|rfl|rfl|rfl <;> first | exact hx' | contradiction
    refine ⟨hu,fun y hy ho => ?_⟩
    have h := (above _ _ ho).2.2
    rcases he _ hy with rfl|rfl|rfl|rfl <;> first | rfl | exact (((by decide) : ¬ _) h).elim
  obtain ⟨x,hx,hx'⟩ := hr 1 G hg 1
  have hu : A ![1,1,0] ≠ 0 := by
    rcases he _ hx' with rfl|rfl|rfl|rfl <;> first | exact hx' | contradiction
  refine ⟨hu,fun y hy ho => ?_⟩
  have h := (above _ _ ho).2.1
  rcases he _ hy with rfl|rfl|rfl|rfl <;> first | rfl | exact (((by decide) : ¬ _) h).elim

#print axioms rich_product
end
end SmithMixed.Flag.Joint.Branch
