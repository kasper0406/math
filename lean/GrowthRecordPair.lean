import GrowthRecordCost

/-! Marginal identities for three finite variables. -/
namespace GrowthRecord
open Finset GrowthFraction Real
noncomputable section
variable {τ α β : Type} [Fintype τ] [Fintype α] [Fintype β]
    (q : τ × α × β → ℝ) (hq : ∑ u, q u = 1) (hq' : ∀ u, 0 ≤ q u)

def fst (u : τ × α) := ∑ j, q (u.1,u.2,j)
def snd (u : τ × β) := ∑ i, q (u.1,i,u.2)

omit [Fintype τ] in
theorem rows (t : τ) : ∑ i, fst q (t,i) = mass q t := by
  rw [mass,Fintype.sum_prod_type]
  rfl

omit [Fintype τ] in
theorem cols (t : τ) : ∑ j, snd q (t,j) = mass q t := by
  rw [mass,Fintype.sum_prod_type]
  exact sum_comm

include hq in
theorem totals : (∑ u, fst q u) = 1 ∧ (∑ u, snd q u) = 1 := by
  constructor <;> rw [Fintype.sum_prod_type] <;> simp only [rows,cols,total q hq]

omit [Fintype τ] in
include hq' in
theorem lower (u : τ × α × β) :
    q u ≤ fst q (u.1,u.2.1) ∧ q u ≤ snd q (u.1,u.2.2) := by
  exact ⟨single_le_sum (f:=fun j => q (u.1,u.2.1,j)) (fun _ _ => hq' _) (mem_univ u.2.2),
    single_le_sum (f:=fun i => q (u.1,i,u.2.2)) (fun _ _ => hq' _) (mem_univ u.2.1)⟩

theorem on_fst (f : τ × α → ℝ) :
    ∑ u, q u * f (u.1,u.2.1) = ∑ u, fst q u * f u := by
  simp only [Fintype.sum_prod_type (α₁ := τ),Fintype.sum_prod_type (α₁ := α),
    fst,Finset.sum_mul]

theorem on_snd (f : τ × β → ℝ) :
    ∑ u, q u * f (u.1,u.2.2) = ∑ u, snd q u * f u := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (α₁:=τ) (α₂:=β)]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [snd,Finset.sum_mul]

def dependence : ℝ := entropy (fst q) + entropy (snd q) - entropy (mass q) - entropy q

include hq hq' in
theorem positive : 0 ≤ dependence q := by
  let r (a : τ × α × β) := fst q (a.1,a.2.1)*snd q (a.1,a.2.2)/mass q a.1
  have ha (u) : 0 ≤ fst q u := sum_nonneg fun _ _ => hq' _
  have hb (u) : 0 ≤ snd q u := sum_nonneg fun _ _ => hq' _
  have hc := nonneg q hq'
  have ht : ∑ u, r u = 1 := by
    rw [Fintype.sum_prod_type,← total q hq]
    refine sum_congr rfl fun t _ => ?_
    simp only [r,Fintype.sum_prod_type (α₁:=α),← sum_div,← Finset.mul_sum,
      cols,← Finset.sum_mul,rows]
    by_cases h : mass q t = 0
    · simp [h]
    field_simp
  have hu (a) (h : 0 < q a) : 0 < fst q (a.1,a.2.1) ∧
      0 < snd q (a.1,a.2.2) ∧ 0 < mass q a.1 :=
    ⟨h.trans_le (lower q hq' a).1,h.trans_le (lower q hq' a).2,h.trans_le (mono q hq' a)⟩
  have hh := upper hq hq' (g:=r)
    (fun a => div_nonneg (mul_nonneg (ha _) (hb _)) (hc _))
    (fun a h => div_pos (mul_pos (hu a h).1 (hu a h).2.1) (hu a h).2.2)
  have he (a) : q a * log (r a) =
      q a * log (fst q (a.1,a.2.1)) + q a * log (snd q (a.1,a.2.2)) -
        q a * log (mass q a.1) := by
    rcases (hq' a).eq_or_lt with h|h
    · simp [← h]
    obtain ⟨hf,hs,hm⟩ := hu a h
    unfold r
    rw [log_div (mul_pos hf hs).ne' hm.ne',log_mul hf.ne' hs.ne']
    ring
  simp only [he,sum_sub_distrib,sum_add_distrib,ht,log_one] at hh
  rw [on_fst q (fun u => log (fst q u)),on_snd q (fun u => log (snd q u)),
    moment q (fun t => log (mass q t))] at hh
  unfold dependence entropy
  unfold entropy at hh
  linarith

#print axioms positive
end
end GrowthRecord
