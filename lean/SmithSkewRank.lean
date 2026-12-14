import SmithSkewForced

/-! Positive weights force the two directions to be independent.
In the presence of a fair axis, balance then suffices. -/
namespace SmithMixed.Flag.Joint.Skew
open Price Matrix Finset Bridge Branch
open scoped Kronecker
noncomputable section
variable {K L F J : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {x y : L → Bit → K}
    {M : ∀ l, Matrix (Bit × B l) (Bit × B l) K}
    {z : ∀ l, Bit × B l → ℝ}

variable (h : Balanced (grid (fun _ : L => Bit)) (pair x y) p)
    (o : L) (ho : (p o).w 0 = (p o).w 1)

theorem kernel {f g : Bit → K} (hz : f 0*g 1 - f 1*g 0 = 0) :
    ∃ v : Bit → K, v ≠ 0 ∧ f 0*v 0 + f 1*v 1 = 0 ∧ g 0*v 0 + g 1*v 1 = 0 := by
  by_cases hf : f = 0
  · subst f
    by_cases hg : g = 0
    · exact ⟨![1,0],by intro h; simpa using congrFun h 0,by simp [hg]⟩
    refine ⟨![g 1,-g 0],?_,by simp,by simp; ring⟩
    intro he
    apply hg
    ext i
    fin_cases i
    · simpa using congrFun he 1
    simpa using congrFun he 0
  refine ⟨![f 1,-f 0],?_,by simp; ring,?_⟩
  · intro he
    apply hf
    ext i
    fin_cases i
    · simpa using congrFun he 1
    simpa using congrFun he 0
  simp
  linear_combination -hz

include h in
theorem independent (l : L) (hp : ∀ i, 0 < (p l).w i) :
    x l 0*y l 1 - x l 1*y l 0 ≠ 0 := by
  intro hz
  obtain ⟨v,hv,hx,hy⟩ := kernel hz
  obtain ⟨j,e,he⟩ := Biased.leg_full l hp h v hv
  let R (w : L → Bit → K) := ∏ k ∈ univ.erase l, w k (e k)
  have heq (w : L → Bit → K) (i : Bit) :
      word w (Function.update e l i) = w l i * R w := by
    unfold word
    rw [← mul_prod_erase _ _ (mem_univ l),Function.update_self]
    congr 1
    exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]
  apply he
  simp only [Biased.unfoldLeg,pair,heq,Fin.sum_univ_two]
  linear_combination R x * hx + R y * hy

def Valid (x y : L → Bit → K) (p : L → Law Bit) :=
  (∀ l, Good (p l) (x l) (y l)) ∧ (∀ l, Good (p l) (y l) (x l)) ∧
    1 ≤ ∑ l, (p l).w 0

theorem forced (h : Balanced (grid (fun _ : L => Bit)) (pair x y) p)
    (o : L) (ho : (p o).w 0 = (p o).w 1)
    (hp : ∀ l i, 0 < (p l).w i) (hl : ∀ l, (p l).w 0 ≤ (p l).w 1) :
    Valid x y p := by
  have hh : Balanced (grid (fun _ : L => Bit)) (pair y x) p := by
    rw [show pair y x = pair x y from funext fun _ => funext fun _ => add_comm _ _]
    exact h
  exact ⟨fun l => ⟨independent h l (hp l),(hl l).eq_or_lt.imp_right (high hh o ho l),hl l⟩,
    fun l => ⟨independent hh l (hp l),(hl l).eq_or_lt.imp_right (high h o ho l),hl l⟩,
    sufficient_mass h o ho⟩

include h ho in
theorem rank_two (hp : ∀ l i, 0 < (p l).w i) (hl : ∀ l, (p l).w 0 ≤ (p l).w 1)
    (hs : Balanced s d q) :
    Balanced ((grid (fun _ : L => Bit)).prod s) (times (pair x y) d) (paired p q) := by
  obtain ⟨hx,hy,hm⟩ := forced h o ho hp hl
  exact product hx hy hm hs

#print axioms forced
#print axioms independent
#print axioms rank_two
end
end SmithMixed.Flag.Joint.Skew
