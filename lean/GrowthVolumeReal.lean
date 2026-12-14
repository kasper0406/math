import GrowthVolumeCost
import GrowthTransferFilter

/-! Explicit determinant inequalities for real matrices. -/
namespace GrowthVolumeLaw.RealInput
open Matrix GrowthTriple GrowthFilter GrowthExact GrowthFraction GrowthTransfer Finset Real
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "n" => (Fintype.card ι : ℝ)
local notation "I" => ι × ι
local notation "M" => Matrix ι ι ℝ
local notation "E" => GrowthTransfer.lift Complex.ofRealHom
variable (A B C : τ → Matrix ι ι ℝ)
  (hid : ∑ t, term (A t) (B t) (C t) = 1)
local notation "g" => (fun t => growth (A t) (B t) (C t))

def volume (A : τ → M) (w : τ → ℝ) :=
  ‖(GrowthFrame.X w A * (GrowthFrame.X w A)ᵀ).det‖

theorem transfer (w : τ → ℝ) : vol (E A) w = volume A w := by
  let X := GrowthFrame.X w A
  have he : GrowthFrame.X w (E A) = X.map Complex.ofRealHom := by
    ext i j : 1
    simp [GrowthFrame.X,GrowthTransfer.lift,X]
  have hs : (X.map Complex.ofRealHom)ᴴ = Xᵀ.map Complex.ofRealHom := by
    ext i j : 1
    simp
  rw [vol,gram,he,hs,← Matrix.map_mul]
  have ht : ((X*Xᵀ).map Complex.ofRealHom).det = Complex.ofRealHom (X*Xᵀ).det :=
    (Complex.ofRealHom.map_det _).symm
  rw [ht,Complex.ofRealHom_eq_coe,Complex.norm_real]
  rfl

omit [Fintype τ] in
theorem costs (t : τ) : growth (E A t) (E B t) (E C t) = g t := by
  have h (x : ℝ) : ‖Complex.ofRealHom x‖ = ‖x‖ := Complex.norm_real x
  simp only [growth,GrowthTransfer.lift,GrowthTransfer.frob _ h]

include hid in
theorem multiplicative (hn : 0 < n) (x y z : τ → ℝ)
    (hx : ∀ t, 0 ≤ x t) (hy : ∀ t, 0 ≤ y t) (hz : ∀ t, 0 ≤ z t)
    {k : ℝ} (hk : 0 < k) (hd : ∀ t, 0 < g t → k * g t ≤ x t * y t * z t) :
    (n^3 * k) ^ Fintype.card I ≤ volume A x * volume B y * volume C z := by
  simp_rw [← transfer]
  refine GrowthVolumeLaw.multiplicative (E A) (E B) (E C) (exact_map Complex.ofRealHom A B C hid)
    hn x y z hx hy hz hk ?_
  simpa only [costs] using hd

def totalVol (p : τ → ℝ) (A : τ → M) := volume A (fun t => p t / ‖A t‖^2)

include hid in
theorem total (hn : 0 < n) :
    (n^3)^Fintype.card I ≤ totalVol g A * totalVol g B * totalVol g C := by
  have hh := GrowthVolumeLaw.total (E A) (E B) (E C)
    (exact_map Complex.ofRealHom A B C hid) hn
  have hn' (F : τ → M) (t : τ) : ‖E F t‖ = ‖F t‖ :=
    GrowthTransfer.frob Complex.ofRealHom Complex.norm_real _
  have hi (F : τ → M) : inverse (E F) g = fun t => g t / ‖F t‖^2 := by
    funext t
    rw [inverse,hn']
  simpa only [scaleVol,transfer,costs,hi,totalVol] using hh

#print axioms transfer
#print axioms multiplicative
#print axioms total

end
end GrowthVolumeLaw.RealInput
