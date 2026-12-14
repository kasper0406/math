import GrowthPulseTrace

/-! The two budgets for arbitrary phase lists. Low-rank changes of
the off-diagonal entries are allowed at every anchor. -/
namespace GrowthPulse
open Finset Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {H A : Type} [Fintype A] [Fintype H] [DecidableEq H]
  {X Y Z : A → Matrix H H ℂ} {a : ℝ}
local notation "n" => (Fintype.card H:ℝ)
local notation "S" => (Fintype.card A:ℝ)
local notation "β" => (S*a)⁻¹
local notation "J" => H × H × H

def risk (M : H → Matrix J J ℂ) := ∑ h, off (M h)
def charge (M : H → Matrix J J ℂ) := ∑ h, ((M h).rank:ℝ)
def extract (M : H → Matrix J J ℂ) : Matrix J J ℂ :=
  of fun u v => M v.2.2 (u.1,v.2.1,u.2.2) (v.1,u.2.1,u.2.2)

theorem extract_le (M : H → Matrix J J ℂ) :
    ‖extract M‖^2 ≤ ∑ h, ‖M h‖^2 := by
  classical
  let f (p : J × J) : H × J × J :=
    (p.2.2.2, (p.1.1,p.2.2.1,p.1.2.2), (p.2.1,p.1.2.1,p.1.2.2))
  have hi : Function.Injective f := by
    rintro ⟨⟨i,k,j⟩,⟨l,o,h⟩⟩ ⟨⟨i',k',j'⟩,⟨l',o',h'⟩⟩ hp
    simp only [f,Prod.mk.injEq] at hp
    rcases hp with ⟨rfl,⟨rfl,rfl,rfl⟩,rfl,rfl,_⟩
    rfl
  let g (q : H × J × J) := ‖M q.1 q.2.1 q.2.2‖^2
  have he : ∑ p : J × J, g (f p) ≤ ∑ q, g q := by
    rw [← sum_image hi.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  simpa only [norm_sq,Fintype.sum_prod_type,g,f,extract,of_apply] using he

theorem floor [Nonempty A] (hx : ∀ s i j, ‖X s i j‖ = 1) (hy : ∀ s j k, ‖Y s j k‖ = 1)
    (L : H → Matrix J J ℂ) (hl : ∀ h p, L h p p = 0) :
    n^6 ≤ (S + (extract L).rank) * ∑ h, ‖(anchor X Y + L) h‖^2 := by
  let K := gram X Y + extract L
  have hd (p : J) : K p p = 1 := by
    unfold K
    rw [Matrix.add_apply,gram_diag X Y hx hy]
    simp [extract,hl]
  have he : n^3 ≤ RCLike.re K.trace := by
    simp only [trace,diag_apply,hd,sum_const,card_univ,nsmul_eq_mul,mul_one,RCLike.natCast_re]
    rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
    exact le_of_eq (by ring)
  have hh := GrowthSpreadNext.trace_rank K (by positivity) he
  have hr : (K.rank:ℝ) ≤ S + (extract L).rank := by
    exact_mod_cast (GrowthSpill.rank_add (gram X Y) (extract L)).trans
      (Nat.add_le_add_right (gram_rank X Y) _)
  have hK : K = extract (anchor X Y + L) := by ext; rfl
  exact le_trans (le_of_eq (by ring)) (hh.trans (mul_le_mul hr
    (by rw [hK]; exact extract_le _) (sq_nonneg _) (by positivity)))

theorem collision [Nonempty A] (hx : ∀ s i j, ‖X s i j‖ = 1) (hy : ∀ s j k, ‖Y s j k‖ = 1)
    (L : H → Matrix J J ℂ) (hl : ∀ h p, L h p p = 0) :
    n^6 ≤ (S + (extract L).rank) * (n*S + charge L + 2*risk (anchor X Y + L)) := by
  have hh := (repair (anchor X Y) L (anchor_le X Y hx hy) hl
    (fun h => Nat.cast_le.mpr (anchor_rank X Y h))
    (le_refl 0) (by
      rw [totals]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)).1
  refine (floor hx hy L hl).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have he (h) : diagMass ((anchor X Y + L) h) = diagMass (anchor X Y h) := by
    simp [diagMass,hl]
  simp only [decompose,he,sum_add_distrib]
  unfold charge risk
  simp only [Pi.add_apply] at *
  linarith

theorem lower [Nonempty A] (hx : ∀ s i j, ‖X s i j‖ = 1) (hy : ∀ s j k, ‖Y s j k‖ = 1) :
    n^6 ≤ S * (n*S + 2*risk (anchor X Y)) := by
  have hh := collision hx hy 0 (by simp)
  have he : extract (0 : H → Matrix J J ℂ) = 0 := by ext; rfl
  simpa [he,charge] using hh

theorem bias [Nonempty A] (hu : GrowthCircuit.Uniform a X Y Z)
    (L : H → Matrix J J ℂ) (hl : ∀ h p, L h p p = 0) :
    n^8 * β^4 ≤ (n*S + charge L) * (n^4 + risk (anchor X Y + L)) := by
  have hb := anchor_le X Y hu.2.2.1 hu.2.2.2.1
  have hh := (repair (anchor X Y) L hb hl
    (fun h => Nat.cast_le.mpr (anchor_rank X Y h))
    (by positivity) (trace_lower hu)).2
  have hd : (∑ h, diagMass (anchor X Y h)) ≤ n^4 := by
    have hu := sum_le_sum (s:=univ) (fun h _ => sum_le_sum (s:=univ) fun p _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hb h p) 2)
    simp only [one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,
      Nat.cast_mul] at hu
    exact hu.trans_eq (by ring)
  unfold charge risk
  refine (le_trans (le_of_eq (by ring)) hh).trans ?_
  simp only [Pi.add_apply]
  exact mul_le_mul_of_nonneg_left (add_le_add_left hd _) (by positivity)

theorem clean [Nonempty A] (hu : GrowthCircuit.Uniform a X Y Z) :
    n^8 * β^4 ≤ n*S * (n^4 + risk (anchor X Y)) := by
  simpa [charge] using bias hu 0 (by simp)

#print axioms collision
#print axioms lower
#print axioms bias
#print axioms clean
end
end GrowthPulse
