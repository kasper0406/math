import GrowthDecompose
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Removing linear dependence from the trace-preserving construction. -/
namespace GrowthIrredundant
open Matrix GrowthExact Finset
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

/-- A finite sum is a sum of nonzero rescalings of a linearly independent
subfamily. Empty support is allowed when the total vanishes. -/
theorem thin_sum {V : Type*} [AddCommGroup V] [Module 𝕜 V] (v : τ → V) :
    ∃ (s : Finset τ) (c : s → 𝕜), (∀ i, c i ≠ 0) ∧
      (∑ i : s, c i • v i) = ∑ t, v t ∧ LinearIndependent 𝕜 (fun i : s => c i • v i) := by
  classical
  obtain ⟨κ,a,ha,hspan,hli⟩ := exists_linearIndependent' 𝕜 v
  let : Fintype κ := Fintype.ofInjective a ha
  have h : ∑ t, v t ∈ Submodule.span 𝕜 (Set.range (v ∘ a)) := by
    rw [hspan]
    exact Submodule.sum_mem _ fun t _ => Submodule.subset_span (Set.mem_range_self t)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp h
  let t := univ.filter fun i => c i ≠ 0
  let s := t.image a
  have hex (i : s) : ∃ j, j ∈ t ∧ a j = i := mem_image.mp i.property
  choose b hb hba using hex
  have inj : Function.Injective b := by
    intro i j he
    exact Subtype.ext (by rw [← hba i, ← hba j, he])
  have hn (i : s) : c (b i) ≠ 0 := (mem_filter.mp (hb i)).2
  refine ⟨s,fun i => c (b i),hn,?_,?_⟩
  · refine Eq.trans ?_ hc
    apply Fintype.sum_of_injective b inj
    · intro j hj
      have hz : c j = 0 := by
        by_contra hne
        have hmem : a j ∈ s := mem_image_of_mem a (mem_filter.mpr ⟨mem_univ _,hne⟩)
        exact hj ⟨⟨a j,hmem⟩, ha (hba _)⟩
      rw [hz, zero_smul]
    · intro i
      simp only [Function.comp_apply, hba]
  · have hl := (hli.comp b inj).units_smul (fun i => Units.mk0 (c (b i)) (hn i))
    have he : (fun i : s => c (b i) • v i) =
        (fun i => Units.mk0 (c (b i)) (hn i)) • ((v ∘ a) ∘ b) := by
      funext i
      change c (b i) • v i = c (b i) • v (a (b i))
      rw [hba]
    rwa [he]

omit [Fintype ι] [DecidableEq ι] in
theorem term_smul (c : 𝕜) (A B C : Matrix ι ι 𝕜) :
    term (c • A) B C = c • term A B C := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩ : 1
  simp only [term_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem append_trace (X Y Z : Option τ → Matrix ι ι 𝕜)
    (hi : LinearIndependent 𝕜 (fun i => term (X (some i)) (Y (some i)) (Z (some i))))
    (hn : ∀ i, IsNilpotent (X (some i) * (Y (some i) * Z (some i))))
    (ht : (term (X none) (Y none) (Z none)).trace ≠ 0) :
    LinearIndependent 𝕜 (fun i => term (X i) (Y i) (Z i)) := by
  refine linearIndependent_option.mpr ⟨hi, ?_⟩
  intro h
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp h
  apply ht
  rw [← hc, Matrix.trace_sum]
  apply sum_eq_zero
  intro i _
  simp only [Function.comp_apply, Matrix.trace_smul, term_trace,
    (Matrix.isNilpotent_trace_of_isNilpotent (hn i)).eq_zero, smul_zero]

/-- Thin the nilpotent part to an independent subset. The one term
with nonzero cyclic trace lies outside its span and is kept unchanged. -/
theorem thin (p : ι) (A B C : τ → Matrix ι ι 𝕜)
    (hN : ∀ t, IsNilpotent (A t * (B t * C t)))
    (hid : (∑ t, term (A t) (B t) (C t)) +
        term (((Fintype.card ι : 𝕜)^3) • Matrix.single p p 1)
          (Matrix.single p p 1) (Matrix.single p p 1) = 1) :
    let e : Matrix ι ι 𝕜 := Matrix.single p p 1
    ∃ (s : Finset τ) (X Y Z : Option s → Matrix ι ι 𝕜),
      X none = ((Fintype.card ι : 𝕜)^3) • e ∧ Y none = e ∧ Z none = e ∧
      (∀ i : s, IsNilpotent (X (some i) * (Y (some i) * Z (some i)))) ∧
      (∑ i, term (X i) (Y i) (Z i)) = 1 ∧
      LinearIndependent 𝕜 (fun i => term (X i) (Y i) (Z i)) := by
  intro e
  obtain ⟨s,c,_,hs,hi⟩ := thin_sum (𝕜 := 𝕜) (fun t => term (A t) (B t) (C t))
  let a := (Fintype.card ι : 𝕜)^3
  let X := fun i : Option s => i.elim (a • e) (fun t => c t • A t)
  let Y := fun i : Option s => i.elim e (fun t => B t)
  let Z := fun i : Option s => i.elim e (fun t => C t)
  have hn (i : s) : IsNilpotent (X (some i) * (Y (some i) * Z (some i))) := by
    change IsNilpotent ((c i • A i) * (B i * C i))
    rw [Matrix.smul_mul]
    exact (hN i).smul _
  have he (i : s) : term (X (some i)) (Y (some i)) (Z (some i)) =
      c i • term (A i) (B i) (C i) := term_smul _ _ _ _
  refine ⟨s,X,Y,Z,rfl,rfl,rfl,hn,?_,append_trace _ _ _ ?_ hn ?_⟩
  · rw [Fintype.sum_option, add_comm]
    simp only [he, hs]
    exact hid
  · simpa only [he] using hi
  · change (term (a • e) e e).trace ≠ 0
    have hm : e * e = e := by
      unfold e
      rw [single_mul_single_same,one_mul]
    have hc : (Fintype.card ι : 𝕜) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨p⟩)).ne'
    rw [term_trace, hm, Matrix.smul_mul, hm, trace_smul,
      show e = Matrix.single p p 1 from rfl, trace_single_eq_same, smul_eq_mul, mul_one]
    exact pow_ne_zero _ hc

/-- Every formula yields a linearly independent one with at most
20R+1 terms. All cyclic products except the distinguished one are
nilpotent. No minimality assumption on the input is needed. -/
theorem formula (p : ι) (A B C : τ → Matrix ι ι 𝕜)
    (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    let e : Matrix ι ι 𝕜 := Matrix.single p p 1
    ∃ (s : Finset (τ × Bool × Bool × Fin 5)) (X Y Z : Option s → Matrix ι ι 𝕜),
      X none = ((Fintype.card ι : 𝕜)^3) • e ∧ Y none = e ∧ Z none = e ∧
      (∀ i : s, IsNilpotent (X (some i) * (Y (some i) * Z (some i)))) ∧
      (∑ i, term (X i) (Y i) (Z i)) = 1 ∧
      LinearIndependent 𝕜 (fun i => term (X i) (Y i) (Z i)) ∧
      Fintype.card (Option s) ≤ 20 * Fintype.card τ + 1 := by
  obtain ⟨A',B',C',hN,hid'⟩ := GrowthDecompose.formula p A B C hid
  obtain ⟨s,X,Y,Z,hX,hY,hZ,hn,hs,hi⟩ := thin p A' B' C' hN hid'
  refine ⟨s,X,Y,Z,hX,hY,hZ,hn,hs,hi,?_⟩
  rw [Fintype.card_option, Fintype.card_coe]
  apply Nat.add_le_add_right
  have hc := Finset.card_le_univ s
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin] at hc
  omega

#print axioms thin_sum
#print axioms append_trace
#print axioms thin
#print axioms formula
end
end GrowthIrredundant
