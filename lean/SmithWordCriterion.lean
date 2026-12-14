import SmithWordSparse

/-! A sparse, asymptotically correct sequence of signed column evaluations
is sufficient for unrestricted products. Conversely a detecting family
already implies the marginal support tests over the same field. -/
namespace SmithMixed.Flag.Joint
open Price Matrix Finset Filter Topology BlockWord
noncomputable section

variable {K L E I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype E]
    {A : L → Type} [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {t : Chart E A} {c : I → E → K} {p : ∀ l, Law (A l)}

/-- For each precision B, one nonzero evaluation on a positive power n
with a diagram on each leg. The permitted count error t may depend on the
leg and grow with n, subject only to B(t+1) ≤ n. -/
def SparseColumns (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)) : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, 0 < n ∧
    ∃ (j : Word n I) (G : L → Subgroup (Slots n)) (x : ∀ l, Word n (A l)),
      pairing (tensorChart n t) (tensorCoeff n c j)
        (fun l => alternant K (G l) (x l)) ≠ 0 ∧
      ∀ l, ∃ u : ℕ, B*(u+1) ≤ n ∧ Diagram (p l) u (x l) (G l)

omit [DecidableEq L] in
theorem ColumnDetection.sparse (h : ColumnDetection t c p) : SparseColumns t c p := by
  obtain ⟨d,u,hd,h⟩ := h
  intro B
  have hh : ∀ᶠ n : ℕ in atTop, ∀ l, B*(u l+1) ≤ n :=
    eventually_all.mpr fun l => eventually_ge_atTop _
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and hh)
  obtain ⟨hn,hu⟩ := hN ((N+1)*d)
    ((Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ hd))
  obtain ⟨j,G,x,hx,hg⟩ := hn (dvd_mul_left _ _)
  exact ⟨_,Nat.mul_pos (Nat.succ_pos N) hd,j,G,x,hx,fun l => ⟨u l,hu l,hg l⟩⟩

omit [DecidableEq L] in
theorem SparseColumns.finite (h : SparseColumns t c p) (hr : Rational p)
    (hp : ∀ l i, 0 < (p l).w i) : FiniteDetection t c p := by
  obtain ⟨M,m,hM,hm,hq,hs,_⟩ := denominator p hr hp
  intro r hpos hlt
  obtain ⟨B,hB⟩ := (eventually_all.mpr fun l =>
    sparse_diagram hpos hlt (hp l) hM (hm l) (hq l) (hs l)).exists
  obtain ⟨n,hn,j,G,x,hx,hg⟩ := h B
  refine ⟨n,hn,j,_,hx,fun l => ?_⟩
  obtain ⟨b,hb,hd⟩ := hg l
  obtain ⟨u,τ,hτ,hu⟩ := hB l n b hb _ _ hd
  exact hτ.witness (p l) K hu

def RationalSparse (K L : Type) [Field K] [Fintype L] [DecidableEq L] : Prop :=
  ∀ (I E : Type) [Fintype I] [Fintype E] (A : L → Type)
    [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)),
    Rational p → (∀ l i, 0 < (p l).w i) → Balanced t c p → SparseColumns t c p

theorem RationalSparse.detection (h : RationalSparse K L) : RationalDetection K L :=
  fun I E _ _ A _ _ t c p hr hp hb => ((h I E A t c p hr hp hb).finite hr hp).detection

theorem RationalColumns.sparse (h : RationalColumns K L) : RationalSparse K L :=
  fun I E _ _ A _ _ t c p hr hp hb => (h I E A t c p hr hp hb).sparse

omit [DecidableEq L] in
theorem admissible_shift {n : ℕ}
    {M : ∀ l, Matrix (Word n (A l)) (Word n (A l)) K}
    {z : ∀ l, Word n (A l) → ℝ}
    (h : Admissible (tensorChart n t) (tensorCoeff n c)
      (fun l => words n (p l)) M z)
    (a : Slots n) :
    Admissible (tensorChart n t) (tensorCoeff n c)
      (fun l => words n (p l)) (fun l => (M l).submatrix id (shift a)) z := by
  refine ⟨fun l => ⟨?_,fun i j hij => ?_⟩,fun j x hx => ?_⟩
  · rw [det_permute']
    exact mul_ne_zero (Units.map (Int.castRingHom K).toMonoidHom _).ne_zero (h.1 l).1
  · exact ((h.1 l).2 i (shift a j) hij).trans_eq
      (Equiv.prod_comp a (fun k => (p l).w (j k)))
  · apply h.2 (shift a j) x
    unfold act
    rw [← Equiv.sum_comp (shift (D := E) a)]
    have he (e : Word n E) : tensorCoeff n c (shift a j) (shift a e) = tensorCoeff n c j e :=
      Equiv.prod_comp a (fun k => c (j k) (e k))
    simp only [he]
    exact hx

theorem Detection.balanced [Nonempty L] (h : Detection t c p)
    (hp : ∀ l i, 0 < (p l).w i) : Balanced t c p := by
  by_contra hn
  obtain ⟨ρ,hρ,hρ',hcheap⟩ := cheap_powers hp hn
  obtain ⟨r,hr,hr',he⟩ := separation_rate hρ hρ' (Fintype.card L)
  obtain ⟨a,ha,ha'⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((ha' r hr hr').and he)
  obtain ⟨hF,hb⟩ := hN ((N+1)*a)
    ((Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ ha))
  obtain ⟨j,F,hF,hf⟩ := hF (dvd_mul_left _ _)
  obtain ⟨M,z,hm,hz,hu⟩ := hcheap ((N+1)*a)
  have hl := obstruction (σ := fun _ => shift) hm
    (fun b => hu _ (admissible_shift hm b)) hF hf
  exact hb.not_ge ((mul_le_of_le_one_right (pow_nonneg hr.le _)
    (pow_le_one₀ hr.le hr'.le)).trans (hl.trans hz))

#print axioms SparseColumns.finite
#print axioms RationalSparse.detection
#print axioms RationalColumns.sparse
#print axioms Detection.balanced
end
end SmithMixed.Flag.Joint
