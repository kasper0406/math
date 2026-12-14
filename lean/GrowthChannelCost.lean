import GrowthChannelCover

/-! The two last legs of each term can both depend on both labels.
The width is measured only after multiplying their matrices. -/
namespace GrowthChannel
open Matrix GrowthAlignment GrowthSignal GrowthExact GrowthSpreadNext Finset
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {U V I L : Type} [Fintype U] [Fintype V] [Fintype I] [DecidableEq I] [Fintype L]
local notation "n" => (Fintype.card I:ℝ)

variable (X : U → Matrix I I ℂ) (Y Z : U → V → Matrix I I ℂ)

def exactTable : Prop := ∑ u, ∑ v, term (X u) (Y u v) (Z u v) = 1

def vector (u : U) (v : V) (p : I × I) : ℂ :=
  (‖X u‖ : ℂ) * (Y u v * Z u v) p.2 p.1

def price (u : U) (v : V) : ℝ := growth (X u) (Y u v) (Z u v)

theorem contracted (ht : exactTable X Y Z) (p q : I × I) :
    ∑ u, ∑ v, unitFactor (X u) p.1 p.2 * vector X Y Z u v q =
      if p=q then (n:ℂ) else 0 := by
  obtain ⟨i,j⟩ := p
  obtain ⟨l,k⟩ := q
  unfold exactTable at ht
  have he (t : I) := congrArg (fun A => A (i,k,t) (l,j,t)) ht
  have hh := sum_congr (s₁:=univ) rfl fun t _ => he t
  simp only [Matrix.sum_apply,term_apply,one_apply,Prod.mk.injEq,and_true,
    sum_const,card_univ,nsmul_eq_mul] at hh
  rw [sum_comm] at hh
  simp_rw [show ∀ u, (∑ t, ∑ v, X u i j * (Y u v k t * Z u v t l)) =
      ∑ v, ∑ t, X u i j * (Y u v k t * Z u v t l) from fun _ => sum_comm] at hh
  have hr (u) : (‖X u‖ : ℂ) * unitFactor (X u) i j = X u i j :=
    GrowthTurn.restore (X u) i j
  simp only [vector,← mul_assoc, mul_comm (unitFactor _ _ _) (Complex.ofReal _),hr]
  simp only [Matrix.mul_apply,Finset.mul_sum]
  refine hh.trans ?_
  by_cases hp : (i,j)=(l,k)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.injEq _ _ _ _ |>.mp hp
    simp
  rw [ite_eq_right hp,ite_eq_right (fun h => hp (Prod.ext h.1 h.2.symm))]
  simp

omit [Fintype U] [Fintype V] in
theorem sized (u : U) (v : V) : ∑ p, ‖vector X Y Z u v p‖^2 ≤ price X Y Z u v ^ 2 := by
  simp only [vector,Fintype.sum_prod_type,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_norm,mul_pow,← Finset.mul_sum]
  rw [sum_comm,← rowSquare,price,growth,mul_assoc,mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_mul _ _) _) (sq_nonneg _)

theorem cost (ht : exactTable X Y Z)
    {d : ℝ} (hd : ∀ v, width (vector X Y Z) v ≤ d) :
    n^8 ≤ total (price X Y Z) ^ 2 * (d * (of (price X Y Z) : Matrix U V ℝ).rank) := by
  have hw (u v) : 0 ≤ price X Y Z u v := by unfold price growth; positivity
  by_cases hn : n = 0
  · rw [hn,zero_pow (by decide : 8 ≠ 0)]
    by_cases hv : Nonempty V
    · have h0 := (show 0 ≤ width (vector X Y Z) hv.some from Nat.cast_nonneg _).trans (hd _)
      positivity
    · have : IsEmpty V := not_nonempty_iff.mp hv
      simp [GrowthSignal.total,GrowthSignal.row]
  have hx (u) : ∑ p : I × I, ‖unitFactor (X u) p.1 p.2‖^2 ≤ 1 := by
    simp only [Fintype.sum_prod_type,← rowSquare]
    exact pow_le_one₀ (norm_nonneg _) (unit_le _)
  have he := bounded _ _ _ hw hx (sized X Y Z) (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn))
    (contracted X Y Z ht) hd
  rw [Fintype.card_prod,Nat.cast_mul] at he
  exact le_trans (le_of_eq (by ring)) he

#print axioms contracted
#print axioms sized
#print axioms cost
end
end GrowthChannel
