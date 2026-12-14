import SmithFlagRepeatProduct
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.FinCases

/-! The characteristic-two instance of Barez, Proposition 9.1.
Uniform balance over a ground field need not tensorize. -/
namespace SmithMixed.Flag.Inseparable
open Price Matrix Finset Rank
noncomputable section

abbrev D := Fin 2
abbrev J := D × D
variable {K : Type} [Field K] (s : K)

def form : Chart (Fin 4) (fun _ : Fin 3 => D) where
  ix l e := if e.val = l.val ∨ e.val = 3 then 1 else 0
  c _ := 0

def coeff (e : Fin 4) := if e.val = 3 then s else 1

def pencil (u v : K) : Matrix D D K := !![v, u; u, s*v]

theorem pencil_det (hs : ∀ t : K, t^2 ≠ s)
    (M : Matrix D D K) (hm : M.det ≠ 0) (i : D) :
    (pencil s (M i 0) (M i 1)).det ≠ 0 := by
  intro h
  simp [pencil,det_fin_two] at h
  by_cases hv : M i 1 = 0
  · have hu : M i 0 = 0 := by
      simpa [hv] using h
    apply hm
    rw [det_fin_two]
    fin_cases i <;> simp_all
  · exact hs (M i 0 / M i 1) (by rw [div_pow,div_eq_iff (pow_ne_zero 2 hv)]; grind)

theorem slice_formula (M : Fin 3 → Matrix D D K) (i j k : D) :
    act form (coeff s) M ![i,j,k] =
      (M 1 * pencil s (M 0 i 0) (M 0 i 1) * (M 2)ᵀ) j k := by
  simp [act,form,coeff,pencil,Fin.sum_univ_succ,Fin.prod_univ_succ,Matrix.mul_apply,D]
  ring

theorem single (hs : ∀ t : K, t^2 ≠ s) :
    Passive (fun _ : Unit => form) (fun _ => coeff s) (fun _ => uniform D) := by
  intro M hM z b hb
  have hw (i : D) : b ≤ z 0 i + (uniform D).mean (z 1) + (uniform D).mean (z 2) := by
    let B := M 1 * pencil s (M 0 i 0) (M 0 i 1) * (M 2)ᵀ
    have hd : B.det ≠ 0 := by
      unfold B
      rw [det_mul,det_mul,det_transpose]
      exact mul_ne_zero (mul_ne_zero (hM 1) (pencil_det s hs (M 0) (hM 0) i)) (hM 2)
    obtain ⟨σ,hn,_⟩ := pivots (p := uniform D) ⟨hd,fun _ _ _ => le_rfl⟩
    have h (k : D) : b ≤ z 0 i + z 1 (σ k) + z 2 k := by
      have hh := hb () ![i,σ k,k] (by rw [slice_formula]; exact hn k)
      simpa [Fin.sum_univ_succ,add_assoc] using hh
    have he : (uniform D).mean (fun k => z 1 (σ k)) = (uniform D).mean (z 1) := by
      rw [← Law.mean_map,law_perm (uniform D) σ (fun _ => rfl)]
    rw [← he]
    simp [uniform,Law.mean,D,Fin.sum_univ_succ]
    linarith [h 0,h 1]
  simp [uniform,Law.mean,D,Fin.sum_univ_succ] at hw ⊢
  linarith [hw.1,hw.2]

def shift : Matrix D D K := Matrix.of fun i j =>
  if j = 0 then s * (1 : Matrix D D K) i 1 else (1 : Matrix D D K) i 0

def shear : Matrix J J K := Matrix.of fun x y =>
  if x.2 = y.2 then (1 : Matrix D D K) x.1 y.1
  else if x.2 = 1 then shift s x.1 y.1 else 0

variable [CharP K 2]

theorem shear_det : (shear s).det ≠ 0 := by
  apply det_ne_zero_of_left_inverse (B := shear s)
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply,J,Fintype.sum_prod_type,shear,D,Fin.sum_univ_succ,
      Matrix.one_apply,CharTwo.add_self_eq_zero]
  grind

def square (x : Fin 3 → J) :=
  act (form.prod form) (fun u => coeff s u.1 * coeff s u.2) (fun _ => shear s) x

def score (x : J) : ℝ := if x.2 = 0 then 1 else 0

set_option maxHeartbeats 1200000 in
theorem degree (x : Fin 3 → J) (h : square s x ≠ 0) : 2 ≤ ∑ l, score (x l) := by
  revert h
  simp [square,act,Chart.prod,form,coeff,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Fin.prod_univ_succ]
  rcases hx : x 0 with ⟨i,a⟩
  rcases hy : x 1 with ⟨j,b⟩
  rcases hz : x 2 with ⟨k,c⟩
  have h4 : (4 : K) = 0 := by rw [show (4 : K) = 2*2 by ring,CharTwo.two_eq_zero,mul_zero]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [score,shear,shift]
  all_goals
    ring_nf
    simp [CharTwo.two_eq_zero,h4]

theorem failure (hs : ∀ t : K, t^2 ≠ s) : ¬ UniformProduct K (Fin 3) := by
  intro h
  have hc := h Unit Unit (Fin 4) (Fin 4) (fun _ => D) (fun _ => D)
    (fun _ => form) (fun _ => form) (fun _ => coeff s) (fun _ => coeff s)
    (fun _ => uniform D) (fun _ => uniform D) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (single s hs) (single s hs)
  have he := hc (fun _ => shear s) (fun _ => shear_det s) (fun _ => score) 2
    (fun _ => degree s)
  norm_num [Fin.sum_univ_succ,Law.prod,Fintype.sum_prod_type,Law.mean,uniform,D,score] at he

theorem single_iff :
    Passive (fun _ : Unit => form) (fun _ => coeff s) (fun _ => uniform D) ↔
      ∀ t : K, t^2 ≠ s := by
  refine ⟨fun h t ht => ?_, single s⟩
  subst s
  let M : Matrix D D K := !![1,0;t,1]
  have hd : M.det ≠ 0 := by simp [M,det_fin_two]
  let z : D → ℝ := fun i => if i = 0 then 1 else 0
  have he : ∀ x : Fin 3 → D, act form (coeff (t^2)) (fun _ => M) x ≠ 0 → 2 ≤ ∑ l, z (x l) := by
    intro x
    have eq : x = ![x 0,x 1,x 2] := by ext i; fin_cases i <;> rfl
    rw [eq,slice_formula]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    generalize x 0 = i
    generalize x 1 = j
    generalize x 2 = k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [M,pencil,D,z,Matrix.mul_apply,Fin.sum_univ_succ,CharTwo.add_self_eq_zero]
    ring_nf
    simp [CharTwo.two_eq_zero]
  have hh := h (fun _ => M) (fun _ => hd) (fun _ => z) 2 (fun _ => he)
  norm_num [Fin.sum_univ_succ,Law.mean,uniform,D,z] at hh

theorem necessary (h : UniformProduct K (Fin 3)) : PerfectField K := by
  have h2 : PerfectRing K 2 := PerfectRing.ofSurjective K 2 (by
    intro a
    by_contra! hne
    exact failure a hne h)
  exact PerfectRing.toPerfectField K 2

#print axioms single
#print axioms degree
#print axioms failure
#print axioms single_iff
#print axioms necessary
end
end SmithMixed.Flag.Inseparable
