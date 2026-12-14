import GrowthSeedCover

/-! Spectral support, including robust bounds for tails outside a product
of three masks. -/
namespace GrowthSeed
open Finset
noncomputable section

variable {A I J K : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype K]
  {c : A → ℝ} {X : A → I → ℝ} {Y : A → J → ℝ} {Z : A → K → ℝ}

theorem Cover.linear (h : Cover c X Y Z) (P : A → Finset I)
    (Q : A → Finset J) (R : A → Finset K) :
    vol I J K ≤ ∑ s, ((P s).card * ((Q s).card * ((R s).card:ℝ)) +
        c s * ((∑ i, X s i) * ((∑ j, Y s j) * ∑ k, Z s k) -
        (∑ i ∈ P s, X s i) * ((∑ j ∈ Q s, Y s j) * ∑ k ∈ R s, Z s k))) := by
  simpa only [total,kept,Real.rpow_one] using h.residual 1 zero_lt_one le_rfl P Q R

theorem Cover.support (h : Cover c X Y Z) (P : A → Finset I)
    (Q : A → Finset J) (R : A → Finset K)
    (hx : ∀ s i, i ∉ P s → X s i = 0)
    (hy : ∀ s j, j ∉ Q s → Y s j = 0)
    (hz : ∀ s k, k ∉ R s → Z s k = 0) :
    vol I J K ≤ ∑ s, (P s).card * ((Q s).card * ((R s).card:ℝ)) := by
  have he {B : Type} [Fintype B] (U : A → B → ℝ) (S : A → Finset B)
      (hu : ∀ s i, i ∉ S s → U s i = 0) (s) :
      ∑ i ∈ S s, U s i = ∑ i, U s i :=
    sum_subset (subset_univ _) fun i _ hi => hu s i hi
  simpa only [he X P hx,he Y Q hy,he Z R hz,sub_self,mul_zero,add_zero] using h.linear P Q R

def Bounded (X : A → I → ℝ) (P : A → Finset I) (d b e : ℝ) : Prop :=
  ∀ s, ((P s).card : ℝ) ≤ d ∧ (∑ i ∈ P s, X s i) ≤ b ∧
    (∑ i, X s i) ≤ (∑ i ∈ P s, X s i) + e

omit [Fintype A] in
theorem bounded_of_square (P : A → Finset I) (d e : ℝ) (hd : ∀ s, ((P s).card : ℝ) ≤ d)
    (hs : ∀ s, ∑ i, X s i ^ 2 ≤ 1) (ht : ∀ s, (∑ i, X s i) ≤ (∑ i ∈ P s, X s i) + e) :
    Bounded X P d (Real.sqrt d) e := by
  intro s
  refine ⟨hd s,?_,ht s⟩
  apply Real.le_sqrt_of_sq_le
  have hh := sum_mul_sq_le_sq_mul_sq (P s) (fun _ => (1:ℝ)) (X s)
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at hh
  apply hh.trans
  apply le_trans _ (hd s)
  exact mul_le_of_le_one_right (Nat.cast_nonneg _)
    ((sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans (hs s))

theorem remainder (x y z u v w b e : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (_hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ha : x ≤ b) (hb : y ≤ b) (hc : z ≤ b) (he : 0 ≤ e)
    (h1 : u ≤ x+e) (h2 : v ≤ y+e) (h3 : w ≤ z+e) :
    u * (v*w) - x * (y*z) ≤ (b+e)^3-b^3 := by
  have hg : 0 ≤ b := hx.trans ha
  calc
    _ ≤ (x+e) * ((y+e)*(z+e)) - x * (y*z) := by gcongr
    _ = e * (y*z + x*z + x*y + (x+y+z)*e + e^2) := by ring
    _ ≤ e * (b*b + b*b + b*b + (b+b+b)*e + e^2) := by gcongr
    _ = _ := by ring

theorem Cover.tail (h : Cover c X Y Z) (P : A → Finset I)
    (Q : A → Finset J) (R : A → Finset K)
    (d b e : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hx : Bounded X P d b e) (hy : Bounded Y Q d b e) (hz : Bounded Z R d b e) :
    vol I J K ≤ Fintype.card A * d^3 + (∑ s, c s) * ((b+e)^3-b^3) := by
  have hh : Fintype.card A * d^3 = ∑ _ : A, d^3 := by simp
  rw [hh,sum_mul,← sum_add_distrib]
  apply (h.linear P Q R).trans
  refine sum_le_sum fun s _ => add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (h.hc _))
  · rw [pow_succ',sq]
    exact mul_le_mul (hx s).1 (mul_le_mul (hy s).1 (hz s).1 (by positivity) hd) (by positivity) hd
  · exact remainder _ _ _ _ _ _ b e
      (sum_nonneg fun i _ => h.hx s i) (sum_nonneg fun j _ => h.hy s j)
      (sum_nonneg fun k _ => h.hz s k) (sum_nonneg fun i _ => h.hx s i)
      (sum_nonneg fun j _ => h.hy s j) (sum_nonneg fun k _ => h.hz s k)
      (hx s).2.1 (hy s).2.1 (hz s).2.1 he (hx s).2.2 (hy s).2.2 (hz s).2.2

#print axioms Cover.support
#print axioms Cover.tail
end
end GrowthSeed
