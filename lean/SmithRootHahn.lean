import SmithHahnStar
import SmithRootPair
import SmithWeakTree

/-! A concrete isometric self-embedding whose image is not dense and
which strictly decreases the optimized price of the binary star. -/
namespace SmithGauge.Hahn
open InseparableStar InseparableStar.Root HahnSeries Real
open scoped NNReal
noncomputable section

local notation "K" => FieldModel
local notation "v" => val Base

def coeffSquare : FieldModel →+* FieldModel where
  toFun x := x.map (frobenius Base 2)
  map_zero' := HahnSeries.map_zero (frobenius Base 2).toMonoidWithZeroHom.toZeroHom
  map_one' := HahnSeries.map_one (frobenius Base 2).toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add (frobenius Base 2).toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul (frobenius Base 2).toNonUnitalRingHom

theorem same_val (x : K) : v (coeffSquare x) = v x := by
  by_cases hx : x = 0
  · simp [hx]
  have hy := (map_ne_zero_iff _ coeffSquare.injective).mpr hx
  have he (j : ℝ) : (coeffSquare x).coeff j ≠ 0 ↔ x.coeff j ≠ 0 :=
    map_ne_zero_iff _ (frobenius Base 2).injective
  have ho : (coeffSquare x).order = x.order := by
    apply le_antisymm
    · by_contra! h
      exact ((he _).mpr (mt coeff_order_eq_zero.mp hx)) (coeff_eq_zero_of_lt_order h)
    · by_contra! h
      exact ((he _).mp (mt coeff_order_eq_zero.mp hy)) (coeff_eq_zero_of_lt_order h)
  apply NNReal.eq
  change (size (coeffSquare x) : ℝ) = size x
  rw [size_ne _ hy,size_ne _ hx,ho]

theorem square_param : (parameter : K)^2 = coeffSquare (parameter : K) := by
  let f := (frobenius Base 2).toMonoidWithZeroHom.toZeroHom
  change (single (0:ℝ) (RatFunc.X:Base))^2 = (single (0:ℝ) (RatFunc.X:Base)).map f
  rw [HahnSeries.map_single,sq,single_mul_single,zero_add]
  exact congrArg (single (0:ℝ)) (pow_two (RatFunc.X:Base)).symm

theorem characteristic : CharP K 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  rw [← single_zero_natCast,CharP.cast_eq_zero Base 2,map_zero]

theorem defect (d l : ℝ) (hd : 0 < d) (hl : 0 < l) (n : ℕ) :
    0 < d*log (32/27) ∧
    treePrice v own (Root.copies exampleTensor (n+1)) (fun _ => d) l =
      ↑(((n:ℝ)+1)*(3*d*log 2) - n*(d*log (32/27))) ∧
    treePrice v own (fun x => coeffSquare (exampleTensor x)) (fun _ => d) l =
      ↑(3*d*log 2 - d*log (32/27)) := by
  let _ : CharP K 2 := characteristic
  have he : log (32/27) = 5*log 2-3*log 3 := by
    rw [show (32:ℝ)/27 = 2^5/3^3 by norm_num,log_div (by norm_num) (by norm_num),log_pow,log_pow]
    norm_num
  refine ⟨mul_pos hd (log_pos (by norm_num)),?_,?_⟩
  · unfold exampleTensor
    rw [equal_power v parameter (dense Base) l hl no_root d hd,he]
    congr 1
    ring
  · unfold exampleTensor
    rw [map_value]
    erw [split_price v (mapRing v v coeffSquare same_val parameter) _ _ (fun _ => hd) hl _
        square_param,equal_W v (dense Base) l hl d hd,he]
    congr 1
    linarith only [show d*(3*binary (1/3)) = d*(3*log 3-2*log 2) by rw [third]]

theorem not_dense : ¬ Weak.DenseImage v coeffSquare := by
  intro h
  have he := Weak.price own v v coeffSquare same_val h exampleTensor tree
    (fun _ => 1) 1 (fun _ => zero_lt_one) zero_lt_one
  obtain ⟨hp,_,hw⟩ := defect 1 1 zero_lt_one zero_lt_one 0
  have he' := (strict_model (fun _ => 1) 1 (fun _ => zero_lt_one) zero_lt_one).1
  rw [he',hw,WithBot.coe_eq_coe] at he
  simp [L] at he
  linarith

theorem restored (w : L → ℝ) (l : ℝ) (hw : ∀ i, 0 < w i) (hl : 0 < l)
    {Q : V → Type} [∀ x,Fintype (Q x)] (H : (∀ x,Q x) → K) :
    treePrice v own (physicalProduct (fun x => coeffSquare (exampleTensor x)) H) w l =
      treePrice v own (fun x => coeffSquare (exampleTensor x)) w l + treePrice v own H w l := by
  let _ : CharP K 2 := characteristic
  exact extend_add v parameter (dense Base) w l hw hl v coeffSquare same_val _ square_param H

#print axioms not_dense
#print axioms restored
#print axioms same_val
#print axioms square_param
#print axioms defect

end
end SmithGauge.Hahn
