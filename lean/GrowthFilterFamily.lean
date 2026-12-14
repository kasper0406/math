import GrowthFilterLower

/-! A single law on the labels, simultaneous for all determinant-normalized filters. -/
namespace GrowthFilter
open Matrix GrowthTriple GrowthExact GrowthJoint.Fejer Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "U" => Matrix (ι × ι) (ι × ι) ℂ
variable (A B C : τ → Matrix ι ι ℂ)
  (L M N : Matrix (ι × ι) (ι × ι) ℂ)
  (hL : ‖L.det‖ = 1) (hM : ‖M.det‖ = 1) (hN : ‖N.det‖ = 1)
  (hid : ∑ t, term (A t) (B t) (C t) = 1)

def family : Set (τ → ℝ) :=
  {y | ∃ L M N : U, ‖L.det‖ = 1 ∧ ‖M.det‖ = 1 ∧ ‖N.det‖ = 1 ∧
    ∀ t, cost A B C L M N t ≤ y t}

omit [Fintype τ] in
theorem nonneg {x : τ → ℝ} (hx : x ∈ family A B C) (i : τ) : 0 ≤ x i := by
  obtain ⟨L,M,N,_,_,_,h⟩ := hx
  exact le_trans (by unfold cost; positivity) (h i)

omit [Fintype τ] in
theorem family_mix {x y : τ → ℝ} (hx : x ∈ family A B C) (hy : y ∈ family A B C) :
    mix x y ∈ family A B C := by
  obtain ⟨D,E,F,hD,hE,hF,h⟩ := hx
  obtain ⟨P,Q,R,hP,hQ,hR,k⟩ := hy
  obtain ⟨X,hX,hx⟩ := middle D P hD hP
  obtain ⟨Y,hY,hy⟩ := middle E Q hE hQ
  obtain ⟨Z,hZ,hz⟩ := middle F R hF hR
  refine ⟨X,Y,Z,hX,hY,hZ,fun t => ?_⟩
  apply le_sqrt_of_sq_le
  refine le_trans ?_ (mul_le_mul (h t) (k t) (by unfold cost; positivity)
    (le_trans (by unfold cost; positivity) (h t)))
  unfold cost
  rw [mul_pow,mul_pow]
  exact (mul_le_mul (mul_le_mul (hx _) (hy _) (by positivity) (by positivity))
    (hz _) (by positivity) (by positivity)).trans_eq (by ring)

def Law (p : τ → ℝ) : Prop :=
  (∑ t, p t) = 1 ∧ (∀ t, 0 ≤ p t) ∧
    ∀ L M N : U, ‖L.det‖ = 1 → ‖M.det‖ = 1 → ‖N.det‖ = 1 →
      (∀ i, 0 < p i → 0 < cost A B C L M N i) ∧
      log (n^3) ≤ GrowthFraction.entropy p + ∑ i, p i * log (cost A B C L M N i)

include hid in
theorem universal (hn : 0 < n) : ∃ p : τ → ℝ, Law A B C p := by
  have he : (family A B C).Nonempty :=
    ⟨cost A B C 1 1 1,1,1,1,by simp,by simp,by simp,fun _ => le_rfl⟩
  have hh (x : τ → ℝ) (hx : x ∈ family A B C) : n^3 ≤ ∑ t, x t := by
    obtain ⟨D,E,F,hD,hE,hF,h⟩ := hx
    exact (lower A B C D E F hD hE hF hid).trans (sum_le_sum (fun i _ => h i))
  obtain ⟨p,hp,hq,hc⟩ := variational (family A B C) he (fun _ => nonneg A B C)
    (fun _ hx _ hy => family_mix A B C hx hy) (by positivity) hh
  exact ⟨p,hp,hq,fun L M N hl hm hn => hc _ ⟨L,M,N,hl,hm,hn,fun _ => le_rfl⟩⟩

#print axioms family_mix
#print axioms universal

end
end GrowthFilter
