import SmithSkewMaximum

/-! No inspection of the high components is needed if the largest
light probability repeats and the light probabilities sum to at least one. -/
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
    (hp : ∀ l i, 0 < (p l).w i) (hl : ∀ l, (p l).w 0 < (p l).w 1)
    (o : L) (hx : x o 1 = 0)

def Repeated (p : L → Law Bit) := ∀ i, ∃ j, i ≠ j ∧ (p i).w 0 ≤ (p j).w 0

def Either (x y : L → Bit → K) (p : L → Law Bit) :=
  Valid x y p ∨ Tied x y p ∨ Tied y x p

include h hp hl hx in
theorem tied_of_zero (hr : Repeated p) : Tied x y p := by
  obtain ⟨j,hj,hk⟩ := hr o
  refine ⟨o,j,hj,hx,le_antisymm (maximal h hp hl o hx j) hk,fun l =>
    ⟨⟨independent h l (hp l),Or.inr (opposite h hp hl o hx l),(hl l).le⟩,
      maximal h hp hl o hx l,fun he => ?_⟩⟩
  have hh : Balanced (grid (fun _ : L => Bit)) (pair y x) p := by
    rw [show pair y x = pair x y from funext fun _ => funext fun _ => add_comm _ _]
    exact h
  exact ⟨independent hh l (hp l),Or.inr (fun hz => he.not_ge (maximal h hp hl l hz o)),(hl l).le⟩

include h hp in
theorem repeated (ho : ∀ l, (p l).w 0 ≤ (p l).w 1)
    (hr : Repeated p) (ht : 1 ≤ ∑ l, (p l).w 0) : Either x y p := by
  by_cases hf : ∃ i, (p i).w 0 = (p i).w 1
  · obtain ⟨i,hi⟩ := hf
    exact Or.inl (forced h i hi hp ho)
  have hs (i) := lt_of_le_of_ne (ho i) (fun hi => hf ⟨i,hi⟩)
  have hh : Balanced (grid (fun _ : L => Bit)) (pair y x) p := by
    rw [show pair y x = pair x y from funext fun _ => funext fun _ => add_comm _ _]
    exact h
  by_cases hx' : ∃ i, x i 1 = 0
  · obtain ⟨i,hi⟩ := hx'
    exact Or.inr (Or.inl (tied_of_zero h hp hs i hi hr))
  by_cases hy : ∃ i, y i 1 = 0
  · obtain ⟨i,hi⟩ := hy
    exact Or.inr (Or.inr (tied_of_zero hh hp hs i hi hr))
  exact Or.inl ⟨fun l => ⟨independent h l (hp l),Or.inr fun e => hy ⟨l,e⟩,ho l⟩,
    fun l => ⟨independent hh l (hp l),Or.inr fun e => hx' ⟨l,e⟩,ho l⟩,ht⟩

theorem either_product (ht : Either x y p) (hs : Balanced s d q) :
    Balanced ((grid (fun _ : L => Bit)).prod s) (times (pair x y) d) (paired p q) := by
  rcases ht with ⟨ha,hb,hc⟩ | he | he
  · exact product ha hb hc hs
  · exact tied_product he hs
  rw [show pair x y = pair y x from funext fun _ => funext fun _ => add_comm _ _]
  exact tied_product he hs

include h hp in
theorem repeated_product (ho : ∀ l, (p l).w 0 ≤ (p l).w 1)
    (hr : Repeated p) (ht : 1 ≤ ∑ l, (p l).w 0) (hs : Balanced s d q) :
    Balanced ((grid (fun _ : L => Bit)).prod s) (times (pair x y) d) (paired p q) :=
  either_product (repeated h hp ho hr ht) hs

#print axioms tied_of_zero
#print axioms repeated
#print axioms repeated_product
end
end SmithMixed.Flag.Joint.Skew
