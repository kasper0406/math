import SmithWitnessAlternant

/-! Characteristic-free straightening by a maximal leading word. A
nonzero value of any linear functional on the relation space is already
detected by one product of column alternants. -/
namespace SmithMixed.Flag.Joint.Highest
open Price Finset
noncomputable section

variable {K D : Type} [Field K] [DecidableEq D] [Fintype D] {n : ℕ}
    {f w : D → ℕ} {F : Word n D → K}

omit [DecidableEq D] in
theorem first_exists (f : D → ℕ) {E : (Word n D → K) → K}
    (h0 : E 0 = 0) (he : E F ≠ 0) : ∃ x, First f F x := by
  classical
  let S := univ.filter (fun x => F x ≠ 0)
  have hn : S.Nonempty := by
    by_contra h
    apply he
    have hh : F = 0 := by
      funext x
      exact by_contra fun hx => h ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    rwa [hh]
  obtain ⟨x,hx,hmin⟩ := exists_min_image S (key f) hn
  exact ⟨x,(mem_filter.mp hx).2,fun y hy => hmin y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩

omit [DecidableEq D] [Fintype D] in
theorem key_injective (hf : Function.Injective f) :
    Function.Injective (key (n := n) f) := by
  intro x y he
  exact funext fun i => hf (congrArg (fun z : Lex (Fin n → ℕ) => ofLex z i) he)

theorem Relations.extract (hf : Function.Injective f) (h : Relations f w F)
    (E : (Word n D → K) → K) (h0 : E 0 = 0)
    (hl : ∀ F H c, E (fun x => F x - c * H x) = E F - c * E H) (he : E F ≠ 0) :
    ∃ x : Word n D, Standard f w x ∧ E (alternant K (group (col x)) x) ≠ 0 := by
  classical
  let S := univ.filter (fun x => ∃ H, Relations f w H ∧ E H ≠ 0 ∧ First f H x)
  obtain ⟨x₀,hx₀⟩ := first_exists f h0 he
  have hn : S.Nonempty := ⟨x₀,mem_filter.mpr ⟨mem_univ _,F,h,he,hx₀⟩⟩
  obtain ⟨x,hx,hmax⟩ := exists_max_image S (key f) hn
  obtain ⟨H,hH,heH,h1⟩ := (mem_filter.mp hx).2
  have hs := hH.standard hf h1
  refine ⟨x,hs,?_⟩
  intro hz
  let A := alternant K (group (col x)) x
  let R := fun y => H y - H x * A y
  have hr : Relations f w R := hH.subtract (hs.relations K) _
  have er : E R ≠ 0 := by
    dsimp [R,A]
    rw [hl,hz,mul_zero,sub_zero]
    exact heH
  obtain ⟨y,hy⟩ := first_exists f h0 er
  have hle := hmax y (mem_filter.mpr ⟨mem_univ _,R,hr,er,hy⟩)
  have hge : key f x ≤ key f y := by
    by_cases hny : H y = 0
    · have ha : A y ≠ 0 := fun h' => hy.1 (by simp [R,hny,h'])
      obtain ⟨a,ha',rfl⟩ := supported ha
      exact hs.minimal ha'
    exact h1.2 y hny
  have hxy := key_injective hf (le_antisymm hge hle)
  exact hy.1 (by rw [← hxy]; simp [R,A,unit])

#print axioms Relations.extract
end
end SmithMixed.Flag.Joint.Highest
