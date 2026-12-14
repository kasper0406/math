import SmithReductionPoint

/-! Lift a single support constraint away from one nonzero base element.
All coefficient fields of a given characteristic are treated together. -/
namespace SmithGauge.Reduction
open Finset
open scoped nonZeroDivisors
noncomputable section

variable {R : Type} [CommRing R] [IsDomain R]
    (K : Type) [Field K] [IsAlgClosed K] [Algebra R K]
    [Module.IsTorsionFree R K] [Algebra.IsAlgebraic R K]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (owner : Half E → V) (r : E → ℕ) {Q : V → Type} [∀ x, Fintype (Q x)]
    (F : (∀ x,Q x) → R)

def network {A : Type} [CommRing A] (T : Tables A owner r Q) (a : ∀ x,Q x) : A :=
  ∑ σ : Label r, (∏ x, T x (a x,fun h => σ h.val)) *
    ∏ e, (1 : Bonds A r) e (σ (e,false)) (σ (e,true))

omit [DecidableEq V] [∀ x,Fintype (Q x)] in
theorem map_network {A L : Type} [CommRing A] [CommRing L] (g : A →+* L)
    (T : Tables A owner r Q) (a : ∀ x,Q x) :
    network owner r (fun i j => g (T i j)) a = g (network owner r T a) := by
  simp [network,Matrix.one_apply]

def Realized (Z : Set (Addresses owner r Q)) {L : Type} [Field L] (φ : R →+* L) : Prop :=
  ∃ T : Tables L owner r Q, evaluate owner r T 1 = (fun a => φ (F a)) ∧
    ∀ i j, (⟨i,j⟩ : Addresses owner r Q) ∈ Z → T i j = 0

omit [DecidableEq V] in
theorem from_ring {A : Type} [CommRing A] (f : R →+* A) (hf : Function.Injective f)
    (T : Tables A owner r Q) (he : ∀ a, network owner r T a = f (F a))
    (Z : Set (Addresses owner r Q)) (hz : ∀ i j, (⟨i,j⟩ : Addresses owner r Q) ∈ Z → T i j = 0) :
    Realized owner r F Z (algebraMap R K) := by
  obtain ⟨L,hL,g,j,hu⟩ := point K f hf
  let : Algebra K L := j.toAlgebra
  let U : Tables L owner r Q := fun i k => g (T i k)
  have hc : evaluate owner r U 1 = fun a => algebraMap K L (algebraMap R K (F a)) := by
    funext a
    exact (map_network owner r g T a).trans ((congrArg g (he a)).trans (hu (F a)))
  obtain ⟨S,hs,hsub⟩ := descend owner r (fun a => algebraMap R K (F a)) U hc
  exact ⟨S,hs,fun i k h => hsub i k ((congrArg g (hz i k h)).trans (map_zero g))⟩

omit [DecidableEq V] in
theorem uniform_one (Z : Set (Addresses owner r Q)) :
    ∃ d : R, d ≠ 0 ∧ ∀ (L : Type) [Field L] (φ : R →+* L), φ d ≠ 0 →
      Realized owner r F Z φ → Realized owner r F Z (algebraMap R K) := by
  classical
  by_cases h : Realized owner r F Z (algebraMap R K)
  · exact ⟨1,one_ne_zero,fun _ _ _ _ _ => h⟩
  by_contra hn
  let I := {d : R // d ≠ 0}
  have hw (d : I) : ∃ (L : Type) (_ : Field L) (φ : R →+* L), φ d.val ≠ 0 ∧
      Realized owner r F Z φ := by
    by_contra hb
    exact hn ⟨d.val,d.property,fun L hL φ hn he => (hb ⟨L,hL,φ,hn,he⟩).elim⟩
  choose L inst φ hp hh using hw
  unfold Realized at hh
  choose T he hz using hh
  let f : R →+* (∀ d,L d) := RingHom.pi φ
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hu
    exact hp ⟨x,hu⟩ (congrFun hx ⟨x,hu⟩)
  let Y : Tables (∀ d,L d) owner r Q := fun i j d => T d i j
  apply h
  apply from_ring K owner r F f hf Y _ Z (fun i j hij => funext fun d => hz d i j hij)
  intro a
  funext d
  exact (map_network owner r (Pi.evalRingHom L d) Y a).symm.trans (congrFun (he d) a)

#print axioms uniform_one

end
end SmithGauge.Reduction
