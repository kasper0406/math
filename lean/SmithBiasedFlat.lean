import SmithBiasedReuse
import SmithLiftSlice

/-! A passive space of rank-at-most-one matrices spanning the first factor
can reproduce any row on any prescribed coordinate. The proof uses all
two-by-two minors, including the polarized identity in characteristic two. -/

namespace SmithMixed.Flag.Joint.Biased
open Price Matrix Finset Bridge
noncomputable section

variable {K I Y D : Type} [Field K] [Fintype I] [Fintype D] [DecidableEq D]
    {C : I → Y → D → K}

def col (C : I → Y → D → K) (w : I → K) (x : Y) (i : D) : K :=
  ∑ j,w j * C j x i

def Flat (C : I → Y → D → K) :=
  ∀ (w : I → K) (x y : Y) (i k : D),
    col C w x i * col C w y k = col C w x k * col C w y i

def Full (C : I → Y → D → K) :=
  ∀ v : D → K, v ≠ 0 → ∃ j y, ∑ i, C j y i * v i ≠ 0

def tag [DecidableEq I] (j : I) (i : I) : K := if j = i then 1 else 0

omit [Fintype D] [DecidableEq D] in
theorem col_tag [DecidableEq I] (j : I) (y : Y) (i : D) :
    col C (tag j) y i = C j y i := by simp [col,tag]

omit [Fintype D] [DecidableEq D] in
theorem polar (hf : Flat C) (w u : I → K) (x y : Y) (i k : D) :
    col C w x i * col C u y k + col C u x i * col C w y k =
      col C w x k * col C u y i + col C u x k * col C w y i := by
  have ha (x i) : col C (w+u) x i = col C w x i + col C u x i := by
    simp [col,add_mul,sum_add_distrib]
  have h := hf (w+u) x y i k
  simp only [ha] at h
  linear_combination h - hf w x y i k - hf u x y i k

omit [DecidableEq D] in
theorem whole (hf : Flat C) (hc : Full C) {x : Y} {a : I} {m : D} (hm : C a x m ≠ 0)
    (v : D → K) (hv : v ≠ 0) : ∃ j, ∑ i, C j x i * v i ≠ 0 := by
  classical
  by_contra! hz
  obtain ⟨j,y,hy⟩ := hc v hv
  have he (k : I) :
      C j x m * (∑ i,C k y i * v i) + C k x m * (∑ i,C j y i * v i) = 0 := by
    have hh := congrArg (fun f : D → K => ∑ i,f i * v i)
      (funext fun i : D => polar hf (tag j) (tag k) x y m i)
    simp only [col_tag,add_mul,sum_add_distrib,mul_assoc,← mul_sum] at hh
    rw [hh]
    have hw (b : I) (z : K) : ∑ i,C b x i * (z * v i) = 0 := by
      simp only [mul_left_comm (C b x _) z,← mul_sum,hz,mul_zero]
    rw [hw,hw,add_zero]
  have hj : C j x m = 0 := by
    have hh (i : D) : C j x m * C j y i = C j x i * C j y m := by
      simpa only [col_tag] using hf (tag j) x y m i
    apply mul_right_cancel₀ hy
    rw [zero_mul,mul_sum]
    simp only [← mul_assoc,hh]
    simp only [mul_assoc,mul_left_comm (C j x _) (C j y m),← mul_sum,hz,mul_zero]
  have hh := he a
  rw [hj,zero_mul,zero_add] at hh
  exact mul_ne_zero hm hy hh

#print axioms whole

theorem copy (hf : Flat C) (hc : Full C) (j : I) (m k : D) :
    ∃ w, ∀ (y : Y) (i : D), col C w y i = if k = i then C j y m else 0 := by
  classical
  by_cases hz : ∀ x,C j x m = 0
  · exact ⟨0,fun y i => by simp [col,hz]⟩
  push Not at hz
  obtain ⟨x,hx⟩ := hz
  choose r hr using Highest.passive_basis (fun j i => C j x i) (whole hf hc hx)
  have he (d i : D) : col C (r d) x i = if d = i then 1 else 0 := hr d i
  have hh (d i : D) (y : Y) (hn : d ≠ i) : col C (r d) y i = 0 := by
    simpa [he,hn] using hf (r d) x y d i
  have hw (d : D) (y : Y) (hn : d ≠ m) : C j x m * col C (r d) y d = C j y m := by
    simpa [col_tag,he,hn,hh d m y hn] using polar hf (tag j) (r d) x y m d
  by_cases ha : ∃ d : D,d ≠ m
  · obtain ⟨d,hd⟩ := ha
    refine ⟨fun i => C j x m * r k i,fun y i => ?_⟩
    rw [show col C (fun i => C j x m * r k i) y i = C j x m * col C (r k) y i by
      simp only [col,mul_assoc,mul_sum]]
    split
    · rename_i hki
      subst i
      by_cases hkm : k = m
      · subst k
        have hdm : col C (r m) y m = col C (r d) y d := by
          simpa [he,hd,hd.symm] using polar hf (r d) (r m) x y d m
        rw [hdm,hw d y hd]
      exact hw k y hkm
    rename_i hki
    rw [hh k i y hki,mul_zero]
  push Not at ha
  exact ⟨tag j,fun y i => by simp only [col_tag,ha i,ha k,ite_true]⟩

#print axioms copy
end
end SmithMixed.Flag.Joint.Biased
