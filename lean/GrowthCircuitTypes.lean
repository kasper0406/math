import GrowthCircuitUniform

/-! Exact real signs after tensor powering. A product of q phases
from a fixed finite alphabet depends only on the count of each letter. -/
namespace GrowthCircuit
open Finset Matrix GrowthExact
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {U H A : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A] {q : ℕ}

abbrev Hist (q : ℕ) (U : Type) := U → Fin (q+1)

def histogram (f : Fin q → U) : Hist q U := fun u =>
  ⟨(univ.filter (fun t => f t = u)).card, Nat.lt_succ_of_le
    ((card_filter_le _ _).trans_eq (by simp))⟩

def weight (g : U → ℂ) (h : Hist q U) := ∏ u, g u ^ (h u).val

omit [DecidableEq U] in
theorem weight_norm (g : U → ℂ) (hg : ∀ u, ‖g u‖ = 1) (h : Hist q U) :
    ‖weight g h‖ = 1 := by simp [weight,norm_prod,hg]

theorem hist_eval (g : U → ℂ) (f : Fin q → U) :
    weight g (histogram f) = ∏ t, g (f t) := by
  simpa only [weight,histogram,prod_const] using Finset.prod_fiberwise' univ f g

abbrev Letter (A H : Type) := A × H × H
abbrev Word (q : ℕ) (H : Type) := Fin q → H
abbrev Test (q : ℕ) (A H : Type) := Hist q (Letter A H) × Bool

def read (X : A → Matrix H H ℂ) (u : Letter A H) := X u.1 u.2.1 u.2.2
def value (X : A → Matrix H H ℂ) (f : Word q A) (i j : Word q H) :=
  ∏ t, X (f t) (i t) (j t)

def phase (X : A → Matrix H H ℂ) (s : Test q A H) := weight (read X) s.1 / 2

def bit (f : Word q A) (s : Test q A H) (i j : Word q H) : ℝ :=
  if s.2 ∨ s.1 = histogram (fun t => (f t,i t,j t)) then 1 else -1

theorem bit_abs (f : Word q A) (s : Test q A H) (i j : Word q H) :
    |bit f s i j| = 1 := by unfold bit; split <;> simp

omit [DecidableEq A] [DecidableEq H] in
theorem phase_norm (X : A → Matrix H H ℂ) (hx : ∀ t i j, ‖X t i j‖ = 1)
    (s : Test q A H) : ‖phase X s‖ = 1/2 := by
  rw [phase,norm_div,weight_norm (read X) (fun u => hx u.1 u.2.1 u.2.2)]
  norm_num

theorem read_signs (X : A → Matrix H H ℂ) (f : Word q A) (i j : Word q H) :
    ∑ s : Test q A H, phase X s * (bit f s i j : ℂ) = value X f i j := by
  let g (t : Fin q) := (f t,i t,j t)
  rw [Fintype.sum_prod_type,sum_eq_single (histogram g)]
  · have hh : weight (read X) (histogram g) = value X f i j := hist_eval (read X) g
    simp only [Fintype.sum_bool,phase,bit,g,or_true,ite_true,
      Complex.ofReal_one,mul_one]
    rw [hh]
    ring
  · intro b _ hb
    simp [bit,phase,show b ≠ histogram (fun t => (f t,i t,j t)) from hb]
  · simp

omit [Fintype H] [DecidableEq A] in
theorem Uniform.power {a : ℝ} {F G K : A → Matrix H H ℂ} (hu : Uniform a F G K)
    (i j k l m o : Word q H) :
    (a:ℂ)^q * ∑ f : Word q A, value F f i m * (value G f j o * value K f k l) =
      if i = l ∧ j = m ∧ k = o then 1 else 0 := by
  have ht := prod_congr (s₁ := univ) (s₂ := univ) rfl
    (fun t _ => hu.game (i t) (j t) (k t) (l t) (m t) (o t))
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Fintype.prod_sum] at ht
  simp only [value]
  rw [ht]
  by_cases h : i = l ∧ j = m ∧ k = o
  · obtain ⟨rfl,rfl,rfl⟩ := h; simp
  rw [ite_eq_right h]
  have he : ∃ t, ¬(i t = l t ∧ j t = m t ∧ k t = o t) := by
    by_contra! hh
    exact h ⟨funext (fun t => (hh t).1),funext (fun t => (hh t).2.1),
      funext (fun t => (hh t).2.2)⟩
  obtain ⟨t,hn⟩ := he
  exact prod_eq_zero (mem_univ t) (ite_eq_right hn)

#print axioms Uniform.power
#print axioms read_signs
end
end GrowthCircuit
