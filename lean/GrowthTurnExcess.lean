import GrowthSpreadOblique
import GrowthTurnSaturation

/-! A quantitative tradeoff between rank surplus and overlap of
different products. Transposing one wire is essential for obtaining
the sum of individual matrix ranks in place of a product of ranks. -/
namespace GrowthTurn
open Matrix GrowthExact GrowthDual Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype τ]

theorem rotate_norm (L D R : Matrix ι ι 𝕜) :
    ‖(Q L)ᴴ * D * Q R‖^2 = ‖D‖^2 := by
  have he := square_trace ((Q L)ᴴ * D * Q R)
  rw [conjTranspose_mul, Matrix.mul_assoc,← Matrix.mul_assoc (Q R),
    unitary,Matrix.one_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc,unitary,
    Matrix.mul_one,square_trace,RCLike.ofReal_inj] at he
  exact he.symm

variable (A B C : τ → Matrix ι ι 𝕜)

theorem overlap_entry (p q : active A) :
    (V A C * U A B) p q =
      ((Q (A p.val.1))ᴴ * (B q.val.1 * C p.val.1 * A q.val.1) * Q (A q.val.1))
        p.val.2 q.val.2 := by
  obtain ⟨⟨s,b⟩,hp⟩ := p
  obtain ⟨⟨t,j⟩,hq⟩ := q
  have he (i : ι) : (A t * Q (A t)) i j = (‖A t‖ : 𝕜) * a (A t) j () i := by
    simp only [a,Matrix.of_apply,Matrix.mul_apply,Finset.mul_sum,← mul_assoc,restore]
  change _ = ((Q (A s))ᴴ * (B t*C s*A t) * Q (A t)) b j
  rw [← Matrix.mul_assoc (Q (A s))ᴴ,← Matrix.mul_assoc (Q (A s))ᴴ,
    Matrix.mul_assoc _ (A t),Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [he,Matrix.mul_apply,Fintype.sum_prod_type,sum_comm]
  simp only [U,V,Matrix.of_apply,conjTranspose_apply,right,left,c,star_star,
    Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Finset.sum_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem overlap_bound :
    ‖V A C * U A B‖^2 ≤ ∑ s, ∑ t, ‖B t * C s * A t‖^2 := by
  let f (p q : τ × ι) := ‖((Q (A p.1))ᴴ * (B q.1 * C p.1 * A q.1) * Q (A q.1))
      p.2 q.2‖^2
  have hn (p q) : 0 ≤ f p q := sq_nonneg _
  rw [GrowthAlignment.rowSquare]
  simp only [overlap_entry]
  change (∑ p : active A, ∑ q : active A, f p q) ≤ _
  have hh (g : τ × ι → ℝ) (hg : ∀ i, 0 ≤ g i) :
      ∑ p : active A, g p ≤ ∑ p, g p := by
    have hu := sum_le_univ_sum_of_nonneg (s:=active A) hg
    rw [← Finset.sum_attach] at hu
    exact hu
  refine le_trans (sum_le_sum (s:=univ) (fun p : active A => fun _ => hh (f p) (hn p))) ?_
  refine le_trans (hh (fun p => ∑ q, f p q) (fun _ => sum_nonneg fun _ _ => hn _ _)) ?_
  simp only [Fintype.sum_prod_type]
  refine le_of_eq (sum_congr rfl fun s _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← rotate_norm (A s) _ (A t),GrowthAlignment.rowSquare]

theorem diag_eq (p : active A) :
    RCLike.re ((V A C * U A B) p p) = gain (A p.val.1) (B p.val.1) (C p.val.1) p.val.2 := by
  rw [gain,← signed_mass,trace_mul_comm,Matrix.trace,Fintype.sum_unique,diag_apply,
    Matrix.mul_apply,Matrix.mul_apply]
  rfl

theorem sum_score :
    GrowthSpread.clipped (V A C * U A B) = ∑ t, ∑ i, score (A t) (B t) (C t) i := by
  let f (z : τ × ι) := score (A z.1) (B z.1) (C z.1) z.2
  have he : ∑ p : active A, f p = ∑ z, f z := by
    apply Fintype.sum_of_injective (fun t : active A => t.val) Subtype.val_injective
    · intro t ht
      apply score_zero
      by_contra hn
      exact ht ⟨⟨t,mem_filter.mpr ⟨mem_univ _,hn⟩⟩,rfl⟩
    · intro t; rfl
  rw [Fintype.sum_prod_type] at he
  simpa only [GrowthSpread.clipped,diag_eq,f,score] using he

/-- Writing m for the total rank and S for the clipped positive trace,
4(N-S)(m-S) ≤ (m-N)(overlap-N). The independent inequality
score_bound gives S³ ≤ Γ²R. -/
theorem surplus (hid : ∑ t, term (A t) (B t) (C t) = 1) :
    let N := (Fintype.card ι : ℝ)^3
    let m := ((∑ t, (A t).rank : ℕ) : ℝ)
    let S := ∑ t, ∑ i, score (A t) (B t) (C t) i
    4 * (N-S) * (m-S) ≤
      (m-N) * ((∑ s, ∑ t, ‖B t * C s * A t‖^2) - N) := by
  classical
  intro N m S
  have he := active_exact A B C hid
  have hi : (V A C * U A B) * (V A C * U A B) = V A C * U A B := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (U A B),he,Matrix.one_mul]
  have ht : RCLike.re (V A C * U A B).trace = N := by
    rw [trace_mul_comm,he,trace_one,RCLike.natCast_re,Fintype.card_prod,
      Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
    unfold N
    ring
  have hn : N ≤ m := by unfold N m; exact_mod_cast count A B C hid
  have h := GrowthSpread.oblique _ hi
  rw [ht,active_card,sum_score] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right
    (overlap_bound A B C) N) (sub_nonneg.mpr hn))

#print axioms surplus
end
end GrowthTurn
