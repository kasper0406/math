import SmithBiasedRich

/-! The heavy slice has an invertible passive mixture. Concentrating one
singular member would otherwise force two incompatible off-diagonal entries. -/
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

omit [Fintype I] in
set_option maxHeartbeats 600000 in
theorem heavy (hp : Skew p) {G : Arm → Mat K} (hc : Carries (Joint.union t c G) p)
    (i : Arm) (hi : i ≠ 0) : ∃ j x, act t (c j) G x ≠ 0 ∧ x 0 = 1 ∧ x i = 1 := by
  by_contra! h
  let z := fun (l : Arm) => if l = 0 ∨ l = i then mark 0 else fun _ => 0
  have hh := hc.test z 1 (by
    intro x hx
    obtain ⟨j,hj⟩ := active.mp hx
    have hu := h j x hj
    clear * - hu hi
    fin_cases i
    · contradiction
    all_goals
      simp [z,mark,Arm,Fin.sum_univ_succ] at hu ⊢
      split_ifs <;> first | norm_num; done | (exfalso; unfold Bit at *; omega))
  have he (f : Arm → ℝ) : ∑ l,f l = f 0 + (f 1 + (f 2 + 0)) := by simp [Arm,Fin.sum_univ_succ]
  rw [he,hp.left,hp.right] at hh
  have hlt : (p 0).w 0 < 1/2 := by linarith [hp.lt,total p]
  fin_cases i
  · contradiction
  all_goals norm_num [z,mark,Law.mean,fair,uniform,Bit,Fin.sum_univ_succ] at hh; linarith

set_option maxHeartbeats 800000 in
theorem wide (hp : Skew p) (ht : Balanced t c p) :
    ∃ w,(row t (blend c w) 1).det ≠ 0 := by
  classical
  by_contra! hz
  obtain ⟨a,x,hx,h0,_⟩ := heavy hp (ht (fun _ => 1) (fun _ => (block_identity _).adapted))
    1 (by decide)
  have hh (j : I) : blend c (tag j) = c j := by funext e; simp [blend,tag]
  have ha : (row t (c a) 1).det = 0 := by rw [← hh a]; exact hz _
  obtain ⟨U,V,hu,hv,hl⟩ := concentrate _ ha
  let G : Arm → Mat K := ![1,U,V]
  have hg (l : Arm) : (G l).det ≠ 0 := by
    fin_cases l
    · simp [G]
    · exact hu
    exact hv
  let H := fun w => U * row t (blend c w) 1 * Vᵀ
  have hn : H (tag a) 0 0 ≠ 0 := by
    have hm : H (tag a) ≠ 0 := by
      intro he
      have hh' : row t (c a) 1 = 0 := by
        unfold H at he
        rw [hh] at he
        have h := congrArg (fun M => U⁻¹ * M * (Vᵀ)⁻¹) he
        simpa [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu),
          Matrix.mul_assoc (row t (c a) 1) Vᵀ,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by rwa [det_transpose] : Vᵀ.det ≠ 0))] using h
      have hw : act t (c a) (fun _ => 1) ![1,x 1,x 2] = 0 := congrArg (fun m => m (x 1) (x 2)) hh'
      exact hx (by rwa [← h0,eta] at hw)
    by_contra he
    apply hm
    ext i j
    change H (tag a) i j = 0
    by_contra hb
    have heq := hl i j (by simpa only [H,hh] using hb)
    rw [heq.1,heq.2] at hb
    exact hb he
  have hf (w) (i j : Bit) : H w i j = act t (blend c w) G ![1,i,j] := by
    rw [formula]
    simp [G,H]
  have add (u w) (i j : Bit) : H (u+w) i j = H u i j + H w i j := by
    rw [hf,hf,hf,← computed,← computed,← computed]
    simp [add_mul,sum_add_distrib]
  have det (w) : (H w).det = 0 := by simp [H,det_mul,hz]
  have he0 : H (tag a) 1 1 = 0 := by
    by_contra h
    exact (by decide : (1:Bit) ≠ 0) (hl 1 1 (by simpa only [H,hh] using h)).1
  have he1 : H (tag a) 1 0 = 0 := by
    by_contra h
    exact (by decide : (1:Bit) ≠ 0) (hl 1 0 (by simpa only [H,hh] using h)).1
  have he2 : H (tag a) 0 1 = 0 := by
    by_contra h
    exact (by decide : (1:Bit) ≠ 0) (hl 0 1 (by simpa only [H,hh] using h)).2
  have hzero (w) : H w 1 1 = 0 := by
    have h := det (tag a + w)
    have h' := det w
    simp only [det_fin_two,add,he0,he1,he2] at h h'
    apply mul_left_cancel₀ hn
    linear_combination h - h'
  have hc := ht G (hp.adapt G hg (by simp [G]))
  have hget (i : Arm) (hi : i ≠ 0) : ∃ w, H w (if i = 1 then 1 else 0) (if i = 2 then 1 else 0) ≠ 0 := by
    obtain ⟨j,y,hy,hy0,hyi⟩ := heavy hp hc i hi
    have he : H (tag j) (y 1) (y 2) ≠ 0 := by rw [hf,hh,← hy0,eta]; exact hy
    refine ⟨tag j,?_⟩
    fin_cases i
    · contradiction
    all_goals
      simp at hyi ⊢
      generalize y 1 = b,y 2 = k at hyi he
      fin_cases b <;> fin_cases k <;> first | exact he | contradiction | exact (he (hzero _)).elim
  obtain ⟨u,hu'⟩ := hget 1 (by decide)
  obtain ⟨w,hw'⟩ := hget 2 (by decide)
  change H u 1 0 ≠ 0 at hu'
  change H w 0 1 ≠ 0 at hw'
  have hprod (v) : H v 0 1 = 0 ∨ H v 1 0 = 0 := by
    simpa [det_fin_two,hzero,mul_eq_zero] using det v
  have h := hprod (u+w)
  rw [add,add,(hprod u).resolve_right hu',(hprod w).resolve_left hw',zero_add,add_zero] at h
  exact h.elim hw' hu'

#print axioms wide
end
end SmithMixed.Flag.Joint.Biased
