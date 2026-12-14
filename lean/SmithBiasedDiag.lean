import SmithBiasedMove

/-! A diagonal pencil with two independent columns and an invertible
high slice. A biased law is a mixture of the fair and high-only laws. -/
namespace SmithMixed.Flag.Joint.Biased
open Price Matrix Finset Bridge
noncomputable section

open Branch Rank
variable {K E I : Type} [Field K] [Fintype E]
    {t : Chart E (fun _ : Arm => Bit)} {c : I → E → K}
    {p : Arm → Law Bit}
variable {F J : Type} [Fintype F] [Fintype I] {B : Arm → Type}
    [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}

theorem interpolate (hp : Skew p) {z : Arm → Bit → ℝ} {b : ℝ}
    (hu : b ≤ ∑ l, (fair l).mean (z l))
    (hh : b ≤ z 0 1 + (fair 1).mean (z 1) + (fair 2).mean (z 2)) :
    b ≤ ∑ l, (p l).mean (z l) := by
  have he := total p
  simp [Arm,Fin.sum_univ_succ] at hu ⊢
  change b ≤ (p 0).mean (z 0) + ((p 1).mean (z 1) + (p 2).mean (z 2))
  rw [hp.left,hp.right]
  have hw : (fair 0).mean (z 0) = (z 0 0 + z 0 1)/2 := by
    norm_num [fair,uniform,Law.mean,Bit,Fin.sum_univ_two]; ring
  change b ≤ (fair 0).mean (z 0) + ((fair 1).mean (z 1) + (fair 2).mean (z 2)) at hu
  rw [hw] at hu
  rw [show (p 0).mean (z 0) = _ from Fin.sum_univ_two (fun i => (p 0).w i * z 0 i)]
  have hx := hp.lt
  have hy := hp.low
  linear_combination 2 * (p 0).w 0 * hu + ((p 0).w 1 - (p 0).w 0) * hh +
    (-b + (fair 1).mean (z 1) + (fair 2).mean (z 2)) * he

theorem cube_id (a : Label → K) (x : Label) : act cube a (fun _ => 1) x = a x := by
  unfold act
  rw [sum_eq_single x]
  · rw [prod_eq_one (fun i _ => by exact Matrix.one_apply_eq _),mul_one]
  · intro y _ hne
    obtain ⟨l,hl⟩ := Function.ne_iff.mp hne
    rw [prod_eq_zero (mem_univ l) (by exact Matrix.one_apply_ne hl.symm),mul_zero]
  · simp

theorem one_eval (a : Label → K) (U : Mat K) (i j : Bit) :
    act cube a (oneLeg 0 U) ![i,j,j] = U i 0 * a ![0,j,j] + U i 1 * a ![1,j,j] := by
  rw [show oneLeg (A := fun _ : Arm => Bit) 0 U = single 0 U from
    funext fun l => by fin_cases l <;> simp [Branch.single,oneLeg],single_act,Fin.sum_univ_two,
    cube_id,cube_id]
  have hu (k : Bit) : Function.update (![i,j,j] : Label) 0 k = ![k,j,j] := by
    funext l; fin_cases l <;> simp
  rw [hu,hu]
  rfl

theorem diag_checks (hp : Skew p) {a : Label → K}
    (h0 : a ![0,0,0] ≠ 0) (h1 : a ![0,1,1] = 0)
    (hi : ∀ i,a ![1,i,i] ≠ 0) :
    Checks 0 cube (fun _ : Unit => a) p := by
  intro U hu
  have hz : U 1 0 = 0 := by_contra fun hn => hp.lt.not_ge (hu.2 _ _ hn)
  have he := hu.1
  rw [det_fin_two,hz,mul_zero,sub_zero] at he
  obtain ⟨h00,h11⟩ := mul_ne_zero_iff.mp he
  apply carries_iff.mpr
  intro z b hb
  have hh (i : Bit) : b ≤ z 0 1 + (z 1 i + z 2 i) := by
    have h := hb ![1,i,i] (active.mpr ⟨(),by rw [one_eval,hz,zero_mul,zero_add]; exact mul_ne_zero h11 (hi _)⟩)
    simpa [Arm,Fin.sum_univ_succ] using h
  have hl : ∃ i,b ≤ z 0 0 + (z 1 i + z 2 i) := by
    have hv : ∃ i,act cube a (oneLeg 0 U) ![0,i,i] ≠ 0 := by
      by_cases hn : U 0 1 = 0
      · exact ⟨0,by rw [one_eval,hn,zero_mul,add_zero]; exact mul_ne_zero h00 h0⟩
      exact ⟨1,by rw [one_eval,h1,mul_zero,zero_add]; exact mul_ne_zero hn (hi _)⟩
    obtain ⟨i,hi⟩ := hv
    exact ⟨i,by simpa [Arm,Fin.sum_univ_succ] using hb ![0,i,i] (active.mpr ⟨(),hi⟩)⟩
  apply interpolate hp
  · obtain ⟨i,hi⟩ := hl
    simp [fair,uniform,Law.mean,Arm,Bit,Fin.sum_univ_succ]
    fin_cases i <;> simp at hi <;> linarith [hh 0,hh 1]
  simp [fair,uniform,Law.mean,Bit,Fin.sum_univ_succ]
  linarith [hh 0,hh 1]

omit [Fintype I] in
theorem diagonal (hp : Skew p) {a : Label → K}
    (h0 : a ![0,0,0] ≠ 0) (h1 : a ![0,1,1] = 0)
    (hi : ∀ i,a ![1,i,i] ≠ 0) (ha : ∀ x,a x ≠ 0 → x 1 = x 2)
    (hs : Balanced s d q) :
    Balanced (cube.prod s) (times (fun _ : Unit => a) d) (paired p q) := by
  let k := fun (l : Arm) (i : Bit) => if l = 2 then 1 - i.val else i.val
  let g := fun (_ : Arm) (i : Bit) => i
  have hg : Follows 0 1 cube (fun _ : Unit => a) g := by
    intro j x hx i h
    fin_cases i
    · contradiction
    · rfl
    exact (ha _ hx).symm
  have hk : Separate 0 1 g k := by
    intro u v h
    have ha := h 1 (by decide)
    have hb := h 2 (by decide)
    fin_cases u <;> fin_cases v <;> simp_all [g,k]
  have hj : ∀ i,Function.Injective (k i) := by
    intro i u v he
    fin_cases i <;> fin_cases u <;> fin_cases v <;> simp_all [k]
  exact checked_product (by decide) hg hk hj (by intro i; rw [hp.left]; norm_num [fair,uniform,Bit])
    (diag_checks hp h0 h1 hi) hs

#print axioms diagonal
end
end SmithMixed.Flag.Joint.Biased
