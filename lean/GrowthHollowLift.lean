import GrowthHollowBlocks
import GrowthCompensate

/-! Transfer from a compressed collection of bands to the original
coefficient spaces. Only the compression Gᴴ D H is constrained. -/
namespace GrowthHollow
open Matrix GrowthExact GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype τ] [DecidableEq τ]


theorem lift_norm (H G : Matrix ι τ 𝕜) (hh : Hᴴ * H = 1) (hg : Gᴴ * G = 1)
    (A : Matrix τ τ 𝕜) :
    ‖H * A * Gᴴ‖^2 = ‖A‖^2 := by
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [← square_trace,← square_trace,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc Gᴴ G,hg,Matrix.one_mul,
    ← Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,← Matrix.mul_assoc Hᴴ,hh,Matrix.one_mul]

theorem swap_nil (U : Matrix ι τ 𝕜) (V : Matrix τ ι 𝕜) (h : IsNilpotent (V * U)) :
    IsNilpotent (U * V) := by
  obtain ⟨k,hk⟩ := h
  have he (n : ℕ) : (U*V)^(n+1) = U * (V*U)^n * V := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,ih,pow_succ]
      simp only [Matrix.mul_assoc]
  exact ⟨k+1,by rw [he,hk,Matrix.mul_zero,Matrix.zero_mul]⟩

theorem lift_nil (H G : Matrix ι τ 𝕜) (D : Matrix ι ι 𝕜)
    (A : Matrix τ τ 𝕜) (hn : IsNilpotent (A * (Gᴴ * D * H))) :
    IsNilpotent (H * A * Gᴴ * D) := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc]
  apply swap_nil
  simpa only [Matrix.mul_assoc] using hn

/-- A witness for the support of the left factor and the compression of
the opposite product. Each band has its own scale and dyadic dimension. -/
def Prepared (A D : Matrix ι ι 𝕜) (r : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
    (I : J → Type) (_ : ∀ j, Fintype (I j)) (_ : ∀ j, DecidableEq (I j))
    (H G : Matrix ι (Σ j, I j) 𝕜) (a d : ∀ j, I j → 𝕜) (k : J → ℕ) (δ : J → ℝ),
    Hᴴ * H = 1 ∧ Gᴴ * G = 1 ∧ A = H * blocks a * Gᴴ ∧ Gᴴ * D * H = blocks d ∧
    (∀ j, Fintype.card (I j) = 2^(k j)) ∧ (∀ j, 0 < δ j) ∧ (∀ j i, δ j ≤ ‖d j i‖) ∧
    (∀ j, ∑ i, a j i * d j i = 0) ∧
    (∑ j, ‖diagonal (a j) * diagonal (d j)‖^2 / (δ j)^2) ≤ 8*r^2

theorem Prepared.split {A D : Matrix ι ι 𝕜} {r : ℝ} (h : Prepared A D r) (hr : 0 ≤ r) :
    ∃ X : Bool → Matrix ι ι 𝕜, X true + X false = A ∧
      (∀ i, IsNilpotent (X i * D)) ∧ ‖X true‖ + ‖X false‖ ≤ 4*r := by
  obtain ⟨J,f,u,I,g,v,H,G,a,d,k,δ,hh,hg,ha,he,hk,hδ,hd,ht,hb⟩ := h
  obtain ⟨B,C,hbc,hn,hm,hs⟩ := simultaneous a d k hk δ hδ hd ht
  refine ⟨fun i => if i then H*B*Gᴴ else H*C*Gᴴ,?_,?_,?_⟩
  · change H*B*Gᴴ + H*C*Gᴴ = _
    rw [← Matrix.add_mul,← Matrix.mul_add,hbc,ha]
  · intro i
    cases i
    · exact lift_nil H G D C (by rw [he]; exact hm)
    · exact lift_nil H G D B (by rw [he]; exact hn)
  · change ‖H*B*Gᴴ‖ + ‖H*C*Gᴴ‖ ≤ _
    have hs' := hs.trans hb
    rw [← lift_norm H G hh hg B,← lift_norm H G hh hg C] at hs'
    nlinarith [sq_nonneg (‖H*B*Gᴴ‖ - ‖H*C*Gᴴ‖)]

open GrowthCompensate

/-- Under per-sign band witnesses and the two norm bounds, one reference
term remains. All sixteen other terms have nilpotent cyclic product. -/
theorem compensate_prepared (A B C AR BR CR BF CF : Matrix ι ι 𝕜)
    {a b c : ℝ} (ha : 0 ≤ a)
    (hp : ∀ x, Prepared (left A AR x) (middle B BR BF x * right C CR CF x) a)
    (hb : ∀ x, ‖middle B BR BF x‖ ≤ 4*b)
    (hc : ∀ x, ‖right C CR CF x‖ ≤ 4*c) :
    ∃ U V W : Signs × Bool → Matrix ι ι 𝕜,
      term A B C = (∑ t, term (U t) (V t) (W t)) + term (-AR) BR CR ∧
      (∀ t, IsNilpotent (U t * (V t * W t))) ∧
      (∑ t, growth (U t) (V t) (W t)) ≤ 64*(a*b*c) := by
  choose X hx hn hs using fun x => (hp x).split ha
  refine ⟨fun t => (8 : 𝕜)⁻¹ • X t.1 t.2,fun t => middle B BR BF t.1,
    fun t => right C CR CF t.1,split_compensate A B C AR BR CR BF CF X hx,?_,
    split_growth B C BR CR BF CF X hs hb hc⟩
  intro t
  rw [Matrix.smul_mul]
  exact (hn t.1 t.2).smul _

end
end GrowthHollow
