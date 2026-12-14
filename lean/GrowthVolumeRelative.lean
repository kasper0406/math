import GrowthVolumeOpposite

/-! A relative error form of the forced opposite diagonal restrictions. -/
namespace GrowthVolume
open Matrix GrowthFrame GrowthExact GrowthSpreadNext GrowthFront GrowthAlignment Finset
open scoped Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι]
    {J : Type} [Fintype J] [DecidableEq J]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)

def width (x : ℝ) : ℕ := ⌊x^2/8⌋₊+1
def height (x r : ℝ) : ℝ := x^3/(2*r)

theorem scales {x r a : ℝ} (hx : 0 < x) (hr : 0 < r) (ha : 0 < a)
    (hu : 64*a^4*r^2 ≤ x^5) :
    0 < height x r ∧ height x r * r < x*(x^2-3*⌊x^2/8⌋₊) ∧
    2*a^3*x^3 + 6*(height x r)^2*width x/a ≤ 7*(height x r)^2*width x/a := by
  have hw : x^2 ≤ 8*(width x : ℝ) := by
    unfold width
    push_cast
    linarith only [Nat.lt_floor_add_one (x^2/8)]
  unfold height
  refine ⟨by positivity,?_,?_⟩
  · have hh : x^3/(2*r)*r = x^3/2 := by field_simp
    rw [hh]
    have hf := Nat.floor_le (show 0 ≤ x^2/8 by positivity)
    linarith only [mul_le_mul_of_nonneg_left hf hx.le,show 0 < x^3 by positivity]
  field_simp
  linarith only [hu,mul_le_mul_of_nonneg_left hw (show 0 ≤ x^3 by positivity)]

local notation "r" => (Fintype.card τ:ℝ)
local notation "L" => Fin (width n)
local notation "W" => Matrix L (ι × ι) 𝕜
variable [Fintype τ] [DecidableEq τ]

def Cancels (A B O : τ → M) (a : ℝ) : Prop :=
  ∃ S : Finset τ, S.card = width n ∧ ∃ X Y Z : W,
    Bound a X ∧ Bound a Y ∧ Bound a Z ∧
    let F := (X ⊗ₖ (Y ⊗ₖ Z))
    let D := (height n r:𝕜) • diagVec L 𝕜
    let E := (height n r)^2 * width n/a
    ‖F * block A B (fun t => (O t)ᵀ) S - D‖^2 ≤ 3*E ∧
    ‖F * block A B (fun t => (O t)ᵀ) Sᶜ + D‖^2 ≤ 7*E

theorem relative (A B O : τ → M) (h : GrowthAlgorithm.Computes A B O)
    {a : ℝ} (ha : 0 < a) (hn : 0 < n) (hu : 64*a^4*r^2 ≤ n^5) :
    Cancels A B O a := by
  have he := GrowthAlgorithm.coefficients _ _ _ h
  have hr := GrowthFold.count A B (fun t => (O t)ᵀ) (fun _ => 1)
    (fun _ => zero_le_one) (by simpa using he) hn
  obtain ⟨hd,hs,hl⟩ := scales hn (lt_of_lt_of_le (by positivity) hr) ha hu
  obtain ⟨S,hS,X,Y,Z,hX,hY,hZ,h₁,h₂⟩ := opposite A B _ he hd ha hs
  rw [Fintype.card_fin] at h₁ h₂
  exact ⟨S,hS,X,Y,Z,hX,hY,hZ,h₁.trans_eq (by unfold width; ring),
    (h₂.trans hl).trans_eq (by ring)⟩

#print axioms relative

end
end GrowthVolume
