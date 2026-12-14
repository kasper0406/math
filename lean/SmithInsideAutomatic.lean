import SmithInsideProduct

/-! No chosen pivot, tie or nonvanishing hypothesis is needed when
the sum of ordered light probabilities is at least one. -/
namespace SmithMixed.Flag.Joint.Inside
open Price Matrix Finset Bridge Branch Biased Skew
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {x y : L → Bit → K} {o j : L}

def Fits (x y : L → Bit → K) (p : L → Law Bit) :=
  Skew.Either x y p ∨ Weighted x y p ∨ Weighted y x p

theorem fits_product (ht : Fits x y p) (hs : Balanced s d q) :
    Balanced ((grid (fun _ : L => Bit)).prod s) (times (pair x y) d) (paired p q) := by
  rcases ht with h | h | h
  · exact either_product h hs
  · exact weighted_product h hs
  rw [show pair x y = pair y x from funext fun _ => funext fun _ => add_comm _ _]
  exact weighted_product h hs

variable (h : Balanced (grid (fun _ : L => Bit)) (pair x y) p)
    (hp : ∀ l i, 0 < (p l).w i) (hl : ∀ l, (p l).w 0 < (p l).w 1)
    (o : L) (hx : x o 1 = 0)

include h hp hl hx in
theorem weighted_of_zero (hr : ¬Repeated p) (ht : Budget p o) : Weighted x y p := by
  refine ⟨o,hx,hp o 0,hl o,ht,Skew.maximal h hp hl o hx,
    fun l => ⟨independent h l (hp l),Or.inr (opposite h hp hl o hx l),(hl l).le⟩,?_⟩
  have hh : Balanced (grid (fun _ : L => Bit)) (pair y x) p := by
    rw [show pair y x = pair x y from funext fun _ => funext fun _ => add_comm _ _]
    exact h
  intro l hl'
  refine ⟨independent hh l (hp l),Or.inr ?_,(hl l).le⟩
  intro he
  apply hr
  intro i
  by_cases hf : i=o
  · subst i
    exact ⟨l,hl'.symm,Skew.maximal h hp hl l he o⟩
  exact ⟨o,hf,Skew.maximal h hp hl o hx i⟩

include h hp in
theorem automatic (ho : ∀ l, (p l).w 0 ≤ (p l).w 1)
    (ht : 1 ≤ ∑ l, (p l).w 0) : Fits x y p := by
  by_cases hr : Repeated p
  · exact Or.inl (Skew.repeated h hp ho hr ht)
  by_cases hf : ∃ i, (p i).w 0 = (p i).w 1
  · obtain ⟨i,hi⟩ := hf
    exact Or.inl (Or.inl (forced h i hi hp ho))
  have hs (i) := lt_of_le_of_ne (ho i) (fun hi => hf ⟨i,hi⟩)
  have hh : Balanced (grid (fun _ : L => Bit)) (pair y x) p := by
    rw [show pair y x = pair x y from funext fun _ => funext fun _ => add_comm _ _]
    exact h
  by_cases hx' : ∃ i, x i 1 = 0
  · obtain ⟨i,hi⟩ := hx'
    exact Or.inr (Or.inl (weighted_of_zero h hp hs i hi hr
      (enough (hp i 0) (hs i) (Skew.maximal h hp hs i hi) ht)))
  by_cases hy : ∃ i, y i 1 = 0
  · obtain ⟨i,hi⟩ := hy
    exact Or.inr (Or.inr (weighted_of_zero hh hp hs i hi hr
      (enough (hp i 0) (hs i) (Skew.maximal hh hp hs i hi) ht)))
  exact Or.inl (Or.inl ⟨fun l => ⟨independent h l (hp l),Or.inr fun e => hy ⟨l,e⟩,ho l⟩,
    fun l => ⟨independent hh l (hp l),Or.inr fun e => hx' ⟨l,e⟩,ho l⟩,ht⟩)

include h hp in
theorem automatic_product (ho : ∀ l, (p l).w 0 ≤ (p l).w 1)
    (ht : 1 ≤ ∑ l, (p l).w 0) (hs : Balanced s d q) :
    Balanced ((grid (fun _ : L => Bit)).prod s) (times (pair x y) d) (paired p q) :=
  fits_product (automatic h hp ho ht) hs

#print axioms weighted_of_zero
#print axioms automatic
#print axioms automatic_product
end
end SmithMixed.Flag.Joint.Inside
