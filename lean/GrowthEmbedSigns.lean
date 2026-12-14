import GrowthDualSigns
import GrowthDualExact

/-! Realization of the signed diagonal sector by actual product
coefficients in the cyclic matrix multiplication tensor. -/

namespace GrowthEmbed
open Matrix Finset GrowthExact GrowthDual
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Mat (ι : Type*) := Matrix (Option ι) (Option ι) ℝ

/-- A coordinate involving three diagonal matrix units. -/
def coord : Signs.Rows ι ↪ Coord (Option ι) :=
  ⟨fun z => (z,z.2.2,z.1,z.2.1), fun _ _ h => congrArg Prod.fst h⟩

omit [DecidableEq ι] in
theorem sum_on (f : Coord (Option ι) → ℝ)
    (hf : ∀ z, coord z.1 ≠ z → f z = 0) :
    ∑ z, f z = ∑ x, f (coord x) := by
  calc
    _ = ∑ z ∈ univ.map coord, f z := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro z _ hz
      exact hf z (fun he => hz (mem_map.mpr ⟨z.1,mem_univ _,he⟩))
    _ = _ := sum_map _ _ _

def sa (t : Signs.Labels ι) : Mat ι :=
  Matrix.diagonal fun i => Signs.w ι t () * match t with
    | none => -(if i=none then 1 else 0)
    | some (h,a,_) => Signs.q * Signs.factor h (Signs.sign a) i

def sb (t : Signs.Labels ι) : Mat ι :=
  Matrix.diagonal fun j => match t with
    | none => if j=none then 1 else 0
    | some (h,_,b) => Signs.factor h (Signs.sign b) j

def sc (t : Signs.Labels ι) : Mat ι :=
  Matrix.diagonal fun k => match t with
    | none => if k=none then 1 else 0
    | some (h,a,b) => Signs.factor h (Signs.sign a * Signs.sign b) k

theorem sign_coord (t : Signs.Labels ι) (z : Signs.Rows ι) :
    term (sa t) (sb t) (sc t) (coord z).1 (coord z).2 = Signs.w ι t () * Signs.X ι z t := by
  obtain ⟨i,j,k⟩ := z
  change term _ _ _ (i,j,k) (k,i,j) = _
  rw [term_apply]
  cases t with
  | none =>
    by_cases hi : i=none <;> by_cases hj : j=none <;> by_cases hk : k=none <;>
      simp [sa,sb,sc,Signs.X,Signs.D,hi,hj,hk]
  | some t =>
    obtain ⟨h,a,b⟩ := t
    simp [sa,sb,sc,Signs.X,mul_assoc]

theorem sign_off (t : Signs.Labels ι) (z : Coord (Option ι)) (hz : coord z.1 ≠ z) :
    term (sa t) (sb t) (sc t) z.1 z.2 = 0 := by
  obtain ⟨⟨i,j,k⟩,l,m,n⟩ := z
  change term _ _ _ (i,j,k) (l,m,n) = _
  rw [term_apply]
  by_cases hi : i=m
  · by_cases hj : j=n
    · by_cases hk : k=l
      · exact (hz (by subst m n l; rfl)).elim
      · simp [sc,hk]
    · simp [sb,hj]
  · simp [sa,hi]

theorem sign_growth (hr : 5 ≤ (Fintype.card ι : ℝ)) (t : Signs.Labels ι) :
    growth (sa t) (sb t) (sc t) = Signs.w ι t () := by
  unfold growth
  apply (sq_eq_sq₀ (by positivity) (Signs.nonnegative hr t)).mp
  rw [← GrowthCut.term_norm, GrowthAlignment.rowSquare, ← Fintype.sum_prod_type']
  rw [sum_on (fun z : Coord (Option ι) => ‖term (sa t) (sb t) (sc t) z.1 z.2‖^2)
      (by intro z hz; simp [sign_off t z hz])]
  simp only [sign_coord, Real.norm_eq_abs,sq_abs,mul_pow,←Finset.mul_sum,
    Signs.column_norm,mul_one]

theorem sign_atom (hr : 5 ≤ (Fintype.card ι : ℝ)) (t : Signs.Labels ι) (z : Signs.Rows ι) :
    atom (sa t) (sb t) (sc t) (coord z).1 (coord z).2 = Signs.X ι z t := by
  have hp : 0 < Signs.w ι t () := by
    cases t with
    | none => change 0 < (Fintype.card ι : ℝ)-1; linarith
    | some _ => change 0 < 2*Signs.q; unfold Signs.q; positivity
  rw [atom,Matrix.smul_apply,sign_growth hr,sign_coord]
  exact inv_mul_cancel_left₀ hp.ne' _

theorem sign_atom_off (t : Signs.Labels ι) (z : Coord (Option ι)) (hz : coord z.1 ≠ z) :
    atom (sa t) (sb t) (sc t) z.1 z.2 = 0 := by
  rw [atom,Matrix.smul_apply,sign_off t z hz,smul_zero]

theorem target_coord (z : Signs.Rows ι) :
    target (Option ι) ℝ (coord z) () = Signs.T ι z () := by
  obtain ⟨i,j,k⟩ := z
  change (1 : Matrix (Signs.Rows ι) (Signs.Rows ι) ℝ) (i,j,k) (k,i,j) = _
  rw [Signs.T,Matrix.of_apply,sum_eq_single i]
  · simp only [Matrix.one_apply, Signs.D, Prod.mk.injEq]
    split_ifs <;> grind
  · intro l _ hl
    simp [Signs.D, Ne.symm hl]
  · simp

theorem sign_sum (i j k l m n : Option ι) :
    ∑ t : Signs.Labels ι, term (sa t) (sb t) (sc t) (i,j,k) (l,m,n) =
      if i=j ∧ j=k then (1 : Matrix (Signs.Rows ι) (Signs.Rows ι) ℝ) (i,j,k) (l,m,n)
      else 0 := by
  by_cases hz : (k,i,j) = (l,m,n)
  · obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj hz |>.imp_right Prod.mk.inj
    have hh : ∑ t : Signs.Labels ι, term (sa t) (sb t) (sc t) (i,j,k) (k,i,j) =
        (1 : Matrix (Signs.Rows ι) (Signs.Rows ι) ℝ) (i,j,k) (k,i,j) := by
      change ∑ t : Signs.Labels ι, term (sa t) (sb t) (sc t) (coord (i,j,k)).1
          (coord (i,j,k)).2 = target (Option ι) ℝ (coord (i,j,k)) ()
      rw [target_coord, ← Signs.exact_diagonal, Matrix.mul_apply]
      exact sum_congr rfl fun t _ => (sign_coord t _).trans (mul_comm _ _)
    rw [hh]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> grind
  · rw [sum_eq_zero (fun t _ => sign_off t ((i,j,k),l,m,n)
      (fun he => hz (congrArg Prod.snd he)))]
    simp only [Matrix.one_apply, Prod.mk.injEq] at *
    split_ifs <;> grind

#print axioms sign_growth
#print axioms sign_sum
end
end GrowthEmbed
