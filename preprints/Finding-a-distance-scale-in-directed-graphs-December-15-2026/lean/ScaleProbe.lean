import PredictBase
namespace CycleSSSP.Kernel
open Prediction
noncomputable section
variable {V : Type} {E : Graph V} {P : Labels V} {h : V → ℝ}
    {B t z : ℝ} {x : V}

def Light (E : Graph V) (h : V → ℝ) (t : ℝ) : Graph V :=
  fun x y w => E x y w ∧ h x + w - h y < t

def Spread (E : Graph V) (P : Labels V) (h : V → ℝ) (B : ℝ) :=
  ∀ x y c d, Least (Walk E P) x c → Least (Walk E P) y d → d-h y ≤ c-h x+B

theorem tight_prefix (p : Walk E P x z) (m : Least (Walk E P) x z)
    (sp : Spread E P h B) (big : B < t) : Walk (Light E h t) P x z := by
  induction p with
  | start s => exact .start s
  | @step u v c w prev edge ih =>
    have prevOpt : Least (Walk E P) u c := by
      refine ⟨prev,?_⟩
      intro a q
      linarith [m.2 _ (.step q edge)]
    exact .step (ih prevOpt) ⟨edge,by linarith [sp _ _ _ _ prevOpt m]⟩

theorem unlight (w : Walk (Light E h t) P x z) : Walk E P x z := by
  induction w with
  | start p => exact .start p
  | step _ e ih => exact .step ih e.1

/-- Failure of a shortest-path solve on *strictly* lighter arcs is
certified by a gap. It forces the scale to be no bigger than the spread. -/
theorem failed_probe {D : Labels V} (sp : Spread E P h B)
    (out : ∀ v c, D v c ↔ Least (Walk (Light E h t) P) v c)
    (witness : Gap E P D x z)
    (att : ∀ a, Walk E P x a → ∃ d, Least (Walk E P) x d) : t ≤ B := by
  have reached : Walk E P x z := by
    rcases witness.1 with a|⟨u,c,w,d,e,rfl⟩
    · exact .start a
    · exact .step (unlight ((out _ _).mp d).1) e
  obtain ⟨d,p⟩ := att _ reached
  by_contra! big
  have onLow : Least (Walk (Light E h t) P) x d :=
    ⟨tight_prefix p.1 p sp big, fun _ q => p.2 _ (unlight q)⟩
  exact witness.2 ⟨d,(out _ _).mpr onLow,p.2 _ reached⟩

theorem width {c μ D : ℝ} (pos : 0 < c)
    (promise : B ≤ c*μ) (failed : t ≤ B) (high : B ≤ D*t) :
    t/c ≤ μ ∧ B ≤ (D*c)*(t/c) := by
  constructor
  · rw [div_le_iff₀ pos,mul_comm]
    exact failed.trans promise
  · rw [mul_assoc, mul_div_cancel₀ _ pos.ne']
    exact high

theorem anchored {a e l b : ℝ} (bound : B ≤ b) (pad : 0 < l)
    (ab : e ≤ a+B) (ba : a ≤ e+B) :
    a-b ≤ e ∧ e < a+b+l := by
  constructor <;> linarith

#print axioms tight_prefix
#print axioms unlight
#print axioms failed_probe
#print axioms width
#print axioms anchored
end
end CycleSSSP.Kernel
