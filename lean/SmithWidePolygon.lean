import SmithWideCharacter

/-! Necessity of all polygon inequalities over any field in the
single-tensor adapted-support model. -/
namespace SmithMixed.Flag.Joint.Wide
open Price Matrix Finset Bridge Branch Biased
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {o j : L}

theorem on_high (c : (L → Bit) → K) :
    act (grid (fun _ : L => Bit)) c (fun _ => (1 : Mat K)) (fun _ => 1) = c (fun _ => 1) := by
  change (∑ e : L → Bit, c e * ∏ l, (1 : Mat K) 1 (e l)) = _
  rw [sum_eq_single (fun _ : L => (1:Bit))]
  · simp
  · intro a _ ha
    have hh : ∃ l, (1:Bit) ≠ a l := by
      by_contra! h'
      exact ha (funext fun l => (h' l).symm)
    obtain ⟨l,hl⟩ := hh
    rw [prod_eq_zero (s:=univ) (f:=fun i => (1 : Mat K) 1 (a i))
      (mem_univ l) (Matrix.one_apply_ne hl),mul_zero]
  simp

theorem polygon {c : Unit → (L → Bit) → K}
    (h : Balanced (grid (fun _ : L => Bit)) c p)
    (o : L) (ho : (p o).w 0 ≤ (p o).w 1) :
    (p o).w 0 ≤ ∑ j ∈ univ.erase o, (p j).w 0 := by
  by_contra! hlt
  let t (a : Bit) := c () (Function.update (fun _ : L => (1:Bit)) o a)
  have ht : t 1 ≠ 0 := by
    have hh : ∑ l, (p l).w 0 < 1 := by
      rw [← add_sum_erase _ (fun l => (p l).w 0) (mem_univ o)]
      linarith only [ho,hlt,bit_total (p o)]
    obtain ⟨i,e,hi,he⟩ := Skew.face h (fun _ => 1) (fun _ => (block_identity _).adapted) _ hh
    cases i
    have hz : e = (fun _ : L => (1:Bit)) := funext fun l => he l (mem_univ l)
    rw [hz] at hi
    have hx : Function.update (fun _ : L => (1:Bit)) o 1 = (fun _ => 1) :=
      Function.update_eq_self _ _
    unfold t
    rw [hx]
    exact (on_high _).symm.trans_ne hi
  let U : Mat K := !![t 1,-t 0;0,1]
  have hu : Adapted (p o) U := by
    refine ⟨by simp [U,det_fin_two,ht],?_⟩
    intro a b he
    fin_cases a <;> fin_cases b <;> first | exact le_rfl | exact ho | simp [U] at he
  let G (k : L) := if k=o then U else 1
  let f (k : L) := if k=o then mark 1 else mark 0
  have ha (l i) : 0 ≤ f l i := by by_cases h' : l = o <;> simp [f,h',mark] <;> split <;> norm_num
  have hh := (h G (Skew.change o U hu)).test f 1 (by
    intro e he
    obtain ⟨i,hi⟩ := active.mp he
    cases i
    have hh (k) := single_le_sum (f:=fun l => f l (e l)) (fun l _ => ha l _) (mem_univ k)
    by_cases h0 : e o = 1
    · simpa [f,mark,h0] using hh o
    by_cases h1 : ∃ k, k ≠ o ∧ e k = 0
    · obtain ⟨k,hk,hz⟩ := h1
      simpa [f,mark,hk,hz] using hh k
    push Not at h1
    have hz : e o = 0 := by unfold Bit at *; omega
    let x := fun a => Function.update (fun _ : L => (1:Bit)) o a
    have hx : Function.Injective x := by
      intro a b he
      simpa [x] using congrFun he o
    have hact : act (grid _) (c ()) G e = ∑ a, t a * U 0 a := by
      symm
      refine Fintype.sum_of_injective x hx _ _ ?_ ?_
      · intro w hw
        have hne : ∃ k, k ≠ o ∧ (1:Bit) ≠ w k := by
          by_contra! h'
          exact hw ⟨w o,funext fun k => by
            by_cases hk : k=o
            · simp [x,hk]
            simpa [x,hk] using h' k hk⟩
        obtain ⟨k,hk,hk'⟩ := hne
        have he' : e k = 1 := by have := h1 k hk; unfold Bit at *; omega
        rw [prod_eq_zero (mem_univ k) (by simp [grid,G,hk,he',hk']),mul_zero]
      intro a
      rw [← mul_prod_erase _ _ (mem_univ o)]
      have hh' (k) (hk : k ∈ univ.erase o) : G k (e k) ((grid (fun _ : L => Bit)).ix k (x a)) = 1 := by
        have hk' := (mem_erase.mp hk).1
        have he' : e k = 1 := by have := h1 k hk'; unfold Bit at *; omega
        simp [G,grid,hk',x,he']
      rw [prod_eq_one hh',mul_one]
      simp [grid,G,hz,x,t]
    exact (hi (by rw [hact,Fin.sum_univ_two]; simp [U]; ring)).elim)
  rw [← add_sum_erase _ (fun l => (p l).mean (f l)) (mem_univ o)] at hh
  have he (k) (hk : k ∈ univ.erase o) : (p k).mean (f k) = (p k).w 0 := by
    simp [f,(mem_erase.mp hk).1,mark,Law.mean]
  rw [sum_congr rfl he,show (p o).mean (f o) = (p o).w 1 by simp [f,mark,Law.mean]] at hh
  linarith only [hh,hlt,bit_total (p o)]

#print axioms polygon
end
end SmithMixed.Flag.Joint.Wide
