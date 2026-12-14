import SmithBranchFlat

/-! A passive direction of dimension two can be isolated after clearing
one cell of the other two legs by a single elementary basis choice. -/
namespace SmithMixed.Flag.Joint.Branch
open Price Matrix Finset
open scoped Kronecker
noncomputable section

open Rank
variable {K E I : Type} [Field K] [Fintype E]
    {t : Chart E (fun _ : Arm => Bit)} {c : I → E → K}
variable [Fintype I] (l : Arm)

def single (a : Arm) (U : Mat K) (j : Arm) : Mat K := if j = a then U else 1

theorem single_act (a : Arm) (U : Mat K) (u : E → K) (y : Label) :
    act t u (single a U) y =
      ∑ i, U (y a) i * act t u (fun _ => 1) (Function.update y a i) := by
  have hh := Flag.act_mul t u (single a U) (fun _ => 1) y
  simp only [Matrix.mul_one] at hh
  rw [hh]
  symm
  have hi : Function.Injective (Function.update y a) := by
    intro i j he
    simpa using congrFun he a
  refine Fintype.sum_of_injective (Function.update y a) hi _ _ ?_ ?_
  · intro x hx
    have hu : ∃ k, k ≠ a ∧ y k ≠ x k := by
      by_contra! h
      exact hx ⟨x a,funext fun k => by
        by_cases he : k = a
        · simp [he]
        simpa [he] using h k he⟩
    obtain ⟨k,hk,hz⟩ := hu
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ k) (by simp [single,hk,hz])) _
  intro i
  rw [← mul_prod_erase _ _ (mem_univ a),Function.update_self]
  have he (k) (hk : k ∈ univ.erase a) :
      single a U k (y k) (Function.update y a i k) = 1 := by
      have hn : k ≠ a := (mem_erase.mp hk).1
      rw [Function.update_of_ne hn]
      simp [single,hn]
  rw [prod_eq_one he,mul_one]
  simp [single]

structure Trio (l a b : Arm) : Prop where
  la : l ≠ a
  lb : l ≠ b
  ab : a ≠ b
  all : ∀ i, i = l ∨ i = a ∨ i = b

theorem trio : ∃ a b, Trio l a b := by
  fin_cases l
  · exact ⟨1,2,by constructor <;> decide⟩
  · exact ⟨0,2,by constructor <;> decide⟩
  exact ⟨0,1,by constructor <;> decide⟩

theorem move_factor {a b : Arm} (h : Trio l a b)
    (ht : Balanced t c fair) (hf : Flat t c l)
    (x : Label) (u : I → K) (hu : col t c l x u ≠ 0) :
    ∃ (G : Arm → Mat K) (r : Bit → I → K) (f : Label → K),
      (∀ j, (G j).det ≠ 0) ∧ (∀ y : Label, y a = 1 → y b = x b → f y = 0) ∧
      (∀ j y, act t (blend c (r j)) G y = (if j = y l then 1 else 0) * f y) ∧
      ∀ i y, post t c G i y ≠ 0 → f y ≠ 0 := by
  classical
  obtain ⟨r,f,-,hr,he⟩ := factor l ht hf x u hu
  have hid (y z : Label) (ha : y a = z a) (hb : y b = z b) : f y = f z := by
    have hz : Function.update y l 0 = Function.update z l 0 := by
      funext i
      rcases h.all i with rfl|rfl|rfl
      · simp
      · simpa [h.la.symm]
      simpa [h.lb.symm]
    have hh : col t c l y (r 0) 0 = col t c l z (r 0) 0 := by
      unfold col atBit
      rw [hz]
    rw [he y,he z,hr] at hh
    simpa using hh
  let A : Mat K := Matrix.of fun i _ => f (Function.update x a i)
  obtain ⟨U,hU,hz⟩ := lower_row A (by simp [A,det_fin_two])
  let g (y : Label) := ∑ i, U (y a) i * f (Function.update y a i)
  have he' (w y) : act t (blend c w) (single a U) y = col t c l x w (y l) * g y := by
    rw [single_act]
    unfold g
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hh := he (Function.update y a i) w (Function.update y a i l)
    unfold col atBit at hh
    rw [Function.update_eq_self,Function.update_of_ne h.la] at hh
    rw [hh,mul_left_comm]
    rfl
  refine ⟨single a U,r,g,fun i => ?_,?_,fun j y => by rw [he',hr],?_⟩
  · unfold single
    split <;> simp [hU]
  · intro y ha hb
    refine Eq.trans ?_ (hz 0)
    unfold g
    rw [ha,Matrix.mul_apply]
    exact sum_congr rfl fun i _ => congrArg (U 1 i * ·)
      (hid _ (Function.update x a i) (by simp) (by simp [h.ab.symm,hb]))
  intro i y hn
  have hi : blend c (fun j => if i = j then 1 else 0) = c i := by
    funext e
    simp [blend]
  have hh := he' (fun j => if i = j then 1 else 0) y
  rw [hi] at hh
  exact (mul_ne_zero_iff.mp (hh.symm.trans_ne hn)).2

#print axioms move_factor
end
end SmithMixed.Flag.Joint.Branch
