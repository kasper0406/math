import SmithBiasedBinary

/-! The binary case also allows zero-weight partner coordinates. -/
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

variable {C : I → Label → K}

theorem relocate (hf : Flat (unfoldLeg 0 C)) (hc : Full (unfoldLeg 0 C))
    (w : I → K) (m : Bit) : ∃ v,∀ i,
      Branch.row cube (blend C v) i =
        if m = i then Branch.row cube (blend C w) 1 else 0 := by
  choose r hr using fun j => copy hf hc j 1 m
  refine ⟨fun i => ∑ j,w j * r j i,fun i => ?_⟩
  ext a b
  have he (k : Bit) : Function.update (![i,a,b] : Label) 0 k = ![k,a,b] := by
    funext l; fin_cases l <;> simp
  have H (j) : ∑ l,r j l * C l ![i,a,b] = if m = i then C j ![1,a,b] else 0 := by
    simpa only [col,unfoldLeg,he] using hr j ![i,a,b] i
  simp only [Branch.row,Matrix.of_apply,cube_id,blend,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,H]
  split <;> simp_all only [ite_true,ite_false,Matrix.of_apply,mul_zero,sum_const_zero,Matrix.zero_apply]

set_option maxHeartbeats 600000 in
theorem flat_all (hp : Skew p) (ht : Balanced cube C p)
    (hf : Flat (unfoldLeg 0 C)) (hs : Balanced s d q) :
    Balanced (cube.prod s) (times C d) (paired p q) := by
  classical
  obtain ⟨w,hw⟩ := wide hp ht
  let H := Branch.row cube (blend C w) 1
  let G : Arm → Mat K := ![1,H⁻¹,1]
  have hg (l) : (G l).det ≠ 0 := by
    fin_cases l
    · simp [G]
    · change H⁻¹.det ≠ 0
      rw [det_nonsing_inv,Ring.inverse_eq_inv]
      exact inv_ne_zero hw
    simp [G]
  have hc := leg_full 0 (by intro i; fin_cases i; exact hp.low; exact hp.low.trans hp.lt) ht
  choose v hv using relocate hf hc w
  have he (m : Bit) (x : Label) :
      act cube (blend C (v m)) G x ≠ 0 ↔ m = x 0 ∧ x 1 = x 2 := by
    rw [formula,hv,hv]
    have hn : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hw)
    change (H⁻¹ * ((1 : Mat K) (x 0) 0 • (if m = 0 then H else 0) +
      (1 : Mat K) (x 0) 1 • (if m = 1 then H else 0)) * (1 : Mat K)ᵀ) (x 1) (x 2) ≠ 0 ↔ _
    generalize x 0 = i
    fin_cases i <;> fin_cases m <;> simp [hn,Matrix.one_apply]
  let g : Arm → Bit → ℝ := ![mark 1,mark 1,mark 0]
  have hi : ∀ i,Function.Injective (g i) := by
    intro i; fin_cases i <;> exact mark_inj _
  have hx (x : Label) (hh : x 1 = x 2) : Exposed cube (post cube C G) g x := by
    refine ⟨v (x 0),?_⟩
    rw [computed]
    refine ⟨(he _ _).mpr ⟨rfl,hh⟩,fun y hy ho => ?_⟩
    obtain ⟨ha,hb⟩ := (he _ _).mp hy
    have hu : mark 1 (x 1) ≤ mark 1 (y 1) := ho 1
    have hz : mark 0 (x 2) ≤ mark 0 (y 2) := ho 2
    rw [← hh,← hb] at hz
    have hxy : y 1 = x 1 := by
      clear * - hu hz
      generalize y 1 = i,x 1 = j at hu hz ⊢
      fin_cases i <;> fin_cases j <;> norm_num [mark] at *
    rw [← eta y,← eta x,← hb,← hh,hxy,ha]
  let T (x : Label) := if x 1 = x 2 then (1:K) else 0
  have ht' : Carries T p := by
    apply carries_iff.mpr
    intro z b hb
    have hh (i : Bit) : b ≤ z 0 i + ((fair 1).mean (z 1) + (fair 2).mean (z 2)) := by
      have h0 := hb ![i,0,0] (by simp [T])
      have h1 := hb ![i,1,1] (by simp [T])
      simp [fair,uniform,Law.mean,Arm,Bit,Fin.sum_univ_succ] at h0 h1 ⊢
      linarith
    have hu := (p 0).mean_mono (f := fun _ => b) (fun i _ => hh i)
    rw [Law.mean_const,Law.mean_add,Law.mean_const] at hu
    have hw (f : Arm → ℝ) : ∑ l,f l = f 0 + (f 1 + f 2) := by simp [Arm,Fin.sum_univ_succ]
    rwa [hw,hp.left,hp.right]
  obtain ⟨u,hu,hu'⟩ := ht'
  refine move G (hp.adapt G hg (by simp [G])) (exposed_product (t := cube) (u := u) hu hi ?_ hs)
  intro x h
  exact hx _ (by simpa [T] using hu' x h)

#print axioms flat_all

theorem binary_all [IsAlgClosed K] {C : I → Label → K}
    (hp : Skew p) (ht : Balanced cube C p)
    (hs : Balanced s d q) :
    Balanced (cube.prod s) (times C d) (paired p q) := by
  by_cases he : ∃ (x y : Label) (w : I → K), minor cube (blend C w) 0 x y ≠ 0
  · obtain ⟨x,y,w,hw⟩ := he
    exact general_position hp ht hw hs
  push Not at he
  have hf : Flat (unfoldLeg 0 C) := by
    intro w x y i j
    have hh := he x y w
    simp only [minor,atBit,cube_id,sub_eq_zero] at hh
    have hc (z : Label) (u : Bit) :
        col (unfoldLeg 0 C) w z u = blend C w (Function.update z 0 u) := rfl
    simp only [hc]
    fin_cases i <;> fin_cases j <;> first | rfl | exact hh | exact hh.symm
  exact flat_all hp ht hf hs

#print axioms binary_all
end
end SmithMixed.Flag.Joint.Biased

namespace SmithGauge
open Price SmithMixed.Flag SmithMixed.Flag.Joint.Branch
open scoped NNReal
noncomputable section

variable {K P Q : Type} [Field K] (v : Valuation K ℝ≥0) [IsAlgClosed (Residue v)]
    [Fintype P] {s : Arm → ℕ} {T : Slot P (fun _ : Arm => 2) → Residue v}
    {U : Slot Q s → Residue v} {p : Arm → Law Bit} {q : ∀ l,Law (Fin (s l))}

theorem biased_binary_all (hp : Joint.Biased.Skew p) (ht : Balanced v T p)
    (hu : Balanced v U q) :
    Balanced v (joinTable (fun _ => 2) s T U) (fun l => joinLaw (p l) (q l)) :=
  site_product v (Joint.Biased.binary_all hp (site_balanced v ht) (site_balanced v hu))

#print axioms biased_binary_all
end
end SmithGauge
