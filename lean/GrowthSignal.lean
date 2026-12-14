import GrowthSignalRank

/-! A rank-sensitive obstruction on a table of coefficient prices.
Arbitrary global changes to the first leg are allowed. -/
namespace GrowthSignal
open Matrix GrowthAlignment GrowthExact GrowthSpreadNext Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 I U V : Type} [RCLike 𝕜] [Fintype I] [DecidableEq I] [Fintype U] [Fintype V]
local notation "n" => (Fintype.card I:ℝ)

variable (X : U → Matrix I I 𝕜) (Y Z : V → Matrix I I 𝕜) (d : U → V → 𝕜)

def tests (c : ℝ) : Prop :=
  ∀ i j l k : I, ∑ u, ∑ v, d u v * (X u i j * (Y v * Z v) k l) =
    if (i,j)=(l,k) then (c:𝕜) else 0

def resolves (m : ℝ) : Prop :=
  ∑ u, ∑ v, d u v • term (X u) (Y v) (Z v) = (m:𝕜) • (1 : Matrix (I × I × I) (I × I × I) 𝕜)

theorem contract {m : ℝ} (ht : resolves X Y Z d m) : tests X Y Z d (m*n) := by
  intro i j l k
  have he (t : I) := congrArg (fun A => A (i,k,t) (l,j,t)) ht
  have hh := sum_congr (s₁:=univ) rfl fun t _ => he t
  simp only [Matrix.sum_apply,Matrix.smul_apply,term_apply,smul_eq_mul,one_apply,
    Prod.mk.injEq,and_true,sum_const,card_univ,nsmul_eq_mul] at hh
  simp only [Matrix.mul_apply,Finset.mul_sum]
  rw [sum_comm] at hh
  simp_rw [show ∀ u, (∑ t, ∑ v, d u v * (X u i j * (Y v k t * Z v t l))) =
      ∑ v, ∑ t, d u v * (X u i j * (Y v k t * Z v t l)) from fun _ => sum_comm] at hh
  refine hh.trans ?_
  by_cases hp : (i,j)=(l,k)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.injEq _ _ _ _ |>.mp hp
    simp [mul_comm]
  rw [ite_eq_right hp,ite_eq_right (fun h => hp (Prod.ext h.1 h.2.symm))]
  simp

theorem normalized_test {c : ℝ} (ht : tests X Y Z d c) :
    tests (unitFactor ∘ X) (unitFactor ∘ Y) (unitFactor ∘ Z)
      (fun u v => d u v * (growth (X u) (Y v) (Z v) : 𝕜)) c := by
  intro i j l k
  refine (sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_).trans (ht i j l k)
  simp only [Function.comp_apply,Matrix.mul_apply,Finset.mul_sum,growth,RCLike.ofReal_mul]
  refine sum_congr rfl fun t _ => ?_
  conv_rhs =>
    rw [← GrowthTurn.restore (X u) i j,← GrowthTurn.restore (Y v) k t,
      ← GrowthTurn.restore (Z v) t l]
  ring

theorem matrix (w : U → V → ℝ) (hw : ∀ u v, ‖d u v‖ * growth (X u) (Y v) (Z v) ≤ w u v)
    {c : ℝ} (hc : 0 < c) (ht : tests X Y Z d c) :
    n^6*c^2 ≤ total w ^ 2 * score w := by
  let A (u : U) (p : I × I) := unitFactor (X u) p.1 p.2
  let B (v : V) (p : I × I) := (unitFactor (Y v) * unitFactor (Z v)) p.2 p.1
  let D u v := d u v * (growth (X u) (Y v) (Z v):𝕜)
  have hd (u v) : ‖D u v‖ ≤ w u v := by
    have hg : 0 ≤ growth (X u) (Y v) (Z v) := by unfold growth; positivity
    simpa only [D,norm_mul,RCLike.norm_ofReal,abs_of_nonneg hg] using hw u v
  have ha (u) : ∑ p, ‖A u p‖^2 ≤ 1 := by
    simp only [A,Fintype.sum_prod_type,← rowSquare]
    exact pow_le_one₀ (norm_nonneg _) (unit_le _)
  have hb (v) : ∑ p, ‖B v p‖^2 ≤ 1 := by
    simp only [B,Fintype.sum_prod_type]
    rw [sum_comm,← rowSquare]
    exact pow_le_one₀ (norm_nonneg _) ((frobenius_norm_mul _ _).trans
      ((mul_le_mul (unit_le _) (unit_le _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))
  have he := cover D w hd A B ha hb hc
    (fun p q => normalized_test X Y Z d ht p.1 p.2 q.1 q.2)
  rw [Fintype.card_prod,Nat.cast_mul] at he
  exact le_trans (le_of_eq (by ring)) he

theorem score_bound (w : U → V → ℝ)
    (hw : ∀ u v, ‖d u v‖ * growth (X u) (Y v) (Z v) ≤ w u v)
    {m : ℝ} (hm : 0 ≤ m) (ht : resolves X Y Z d m) :
    n^8*m^2 ≤ total w ^2 * score w := by
  by_cases hp : 0 < m*n
  · exact le_trans (le_of_eq (by ring)) (matrix X Y Z d w hw hp (contract X Y Z d ht))
  have hr (u v) : 0 ≤ w u v := le_trans (by unfold growth; positivity) (hw u v)
  have he : m*n=0 := le_antisymm (not_lt.mp hp) (by positivity)
  have hu : n^8*m^2=0 := by rw [show n^8*m^2 = n^6*(m*n)^2 by ring,he]; ring
  rw [hu,score_eq w hr]
  positivity

theorem rank_bound (w : U → V → ℝ)
    (hw : ∀ u v, ‖d u v‖ * growth (X u) (Y v) (Z v) ≤ w u v)
    {m : ℝ} (hm : 0 ≤ m) (ht : resolves X Y Z d m) :
    n^8*m^2 ≤ total w ^2 * ((of w : Matrix U V ℝ).rank:ℝ) := by
  have hr (u v) : 0 ≤ w u v := le_trans (by unfold growth; positivity) (hw u v)
  exact (score_bound X Y Z d w hw hm ht).trans (mul_le_mul_of_nonneg_left
    (score_rank w hr) (sq_nonneg _))

#print axioms matrix
#print axioms score_bound
#print axioms rank_bound
end
end GrowthSignal
