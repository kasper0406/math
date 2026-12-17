import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Local certificates for gate and component bounds for undirected graphs. -/
namespace CycleSSSP.Iris

inductive Walk {V : Type} (edge : V → V → ℝ → Prop) : V → V → ℝ → Prop where
  | stop (x : V) : Walk edge x x 0
  | step {x y z : V} {w c : ℝ} : edge x y w → Walk edge y z c → Walk edge x z (w+c)

theorem telescope {V : Type} {edge : V → V → ℝ → Prop} {x y : V} {c : ℝ}
    (path : Walk edge x y c) {h : V → ℝ}
    (valid : ∀ u v w, edge u v w → h u ≤ w + h v) : h x ≤ c + h y := by
  induction path with
  | stop => simp
  | step e _ ih =>
    have t := valid _ _ _ e
    linarith

/-- A conditional proof using the last gate on the actual minimizing route.
L is a component bound relative to a pivot. D bounds the pivot-to-gate walk.
The potentials need not be nonnegative. -/
theorem witnessSlack {V : Type} {edge : V → V → ℝ → Prop} {x y : V} {c : ℝ}
    {h : V → ℝ} {dg dq b D L R w p dx dy lower price tail : ℝ}
    (path : Walk edge x y c)
    (valid : ∀ u v e, edge u v e → h u ≤ e + h v)
    (atTarget : h y = -p)
    (suffix : b = dg+w+c)
    (pivot : dq ≤ dg+D)
    (gate : L+D ≤ w+h x)
    (upper : dy ≤ dq+R+tail)
    (start : b+lower ≤ dx)
    (cut : R+tail < lower+price+p+L) :
    dy < dx+price := by
  have t := telescope path valid
  linarith

theorem substitute {b dg m w : ℝ} (arrival : dg+w = b)
    (least : m ≤ w) (offer : b ≤ dg+m) : dg+m=b := by linarith

theorem predecessor {b dp w m t : ℝ} (arrival : dp+w+m = b)
    (replace : t ≤ w+m) : dp+t ≤ b := by linarith

theorem shiftedTest {b dx dy dg m U lower w : ℝ}
    (entry : b = dg+m) (lo : b+lower ≤ dx) (hi : dy ≤ dg+U)
    (cut : U < lower+w+m) : dy < dx+w := by linarith

/-- A relaxation that violates an edge cannot belong to any feasible
minorant still bounded above by the current labels. -/
theorem forced {x y w a b : ℝ} (bad : x+w < y)
    (bound : a ≤ x) (valid : b ≤ a+w) : b < y := by linarith

theorem floorSafe {x w a b : ℝ} (bound : a ≤ x) (valid : b ≤ a+w) :
    b ≤ x+w := by linarith

theorem crossSum {a b c d : ℝ} : a-b < c-d ↔ a+d < c+b := by
  constructor <;> intro t <;> linarith

/-- A shortest route visiting the anchor cannot give a tight positive return. -/
theorem visitedAnchor {dr dx w : ℝ} (visit : dr ≤ dx) (pos : 0 < w) :
    dr < dx+w := by linarith

/-- Reverse the interior suffix in the symmetric graph to telescope a lower
bound on the cost of finishing at the tail x of the proposed return. -/
theorem avoidSlack {V : Type} {edge : V → V → ℝ → Prop} {x y : V} {c : ℝ}
    {h : V → ℝ} {dg dr dx R t w : ℝ}
    (path : Walk edge x y c)
    (valid : ∀ u v e, edge u v e → h u ≤ e + h v)
    (contact : h y + R ≤ t)
    (offer : dr ≤ dg + R)
    (suffix : dx = dg + t + c)
    (cut : 0 < h x + w) : dr < dx + w := by
  have l := telescope path valid
  linarith

#print axioms visitedAnchor
#print axioms avoidSlack
#print axioms telescope
#print axioms witnessSlack
#print axioms substitute
#print axioms predecessor
#print axioms shiftedTest
#print axioms forced
#print axioms floorSafe
#print axioms crossSum
end CycleSSSP.Iris
