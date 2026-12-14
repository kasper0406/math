import SmithBranchGeneric
import SmithLiftOne

/-! Families missing all rank-two mixtures on a fixed leg. -/
namespace SmithMixed.Flag.Joint.Branch
open Price Matrix Finset
open scoped Kronecker
noncomputable section

open Rank
variable {K E I : Type} [Field K] [Fintype E]
    {t : Chart E (fun _ : Arm => Bit)} {c : I → E → K}
variable [Fintype I] (l : Arm)

def Flat (t : Chart E (fun _ : Arm => Bit)) (c : I → E → K) (l : Arm) :=
  ∀ x y w, minor t (blend c w) l x y = 0

def col (t : Chart E (fun _ : Arm => Bit)) (c : I → E → K) (l : Arm)
    (x : Label) (w : I → K) := atBit t (blend c w) l x

theorem col_add (x : Label) (u w : I → K) (i : Bit) :
    col t c l x (u+w) i = col t c l x u i + col t c l x w i := by
  simp [col,weighted,add_mul,sum_add_distrib]

theorem cross (h : Flat t c l) (x y : Label) (u w : I → K) :
    col t c l x u 0 * col t c l y w 1 + col t c l x w 0 * col t c l y u 1 =
    col t c l x u 1 * col t c l y w 0 + col t c l x w 1 * col t c l y u 0 := by
  have he (v) : col t c l x v 0 * col t c l y v 1 - col t c l x v 1 * col t c l y v 0 = 0 :=
    h x y v
  have ha := he (u+w)
  simp only [col_add] at ha
  linear_combination ha - he u - he w

theorem dualcol (h : Balanced t c fair) (v : Bit → K) (hv : v ≠ 0) :
    ∃ (y : Label) (w : I → K), ∑ i, col t c l y w i * v i ≠ 0 := by
  classical
  obtain ⟨j,y,he⟩ := Highest.full_slice l
    (by intro i; norm_num [fair,uniform,Bit]) h v hv
  refine ⟨y,fun i => if j = i then 1 else 0,?_⟩
  have hh (i : Bit) (e : E) :
      ∏ k, (1 : Mat K) (Function.update y l i k) (t.ix k e) =
        (if i = t.ix l e then 1 else 0) *
          ∏ k ∈ univ.erase l, (1 : Mat K) (y k) (t.ix k e) := by
    rw [← mul_prod_erase _ _ (mem_univ l),Function.update_self,Matrix.one_apply]
    exact congrArg (_ * ·) (prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1])
  simp only [col,atBit,act,blend,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,hh,sum_mul]
  rw [sum_comm]
  refine Eq.trans_ne (sum_congr rfl fun e _ => ?_) he
  simp [ite_mul,mul_ite]
  ring

theorem factor (h : Balanced t c fair) (hf : Flat t c l) (x : Label) (u : I → K)
    (hu : col t c l x u ≠ 0) :
    ∃ (r : Bit → I → K) (f : Label → K), f x = 1 ∧
      (∀ j i, col t c l x (r j) i = if j = i then 1 else 0) ∧
      ∀ y w i, col t c l y w i = col t c l x w i * f y := by
  classical
  have hs : ∀ v : Bit → K, v ≠ 0 →
      ∃ j, ∑ i, atBit t (c j) l x i * v i ≠ 0 := by
    intro v hv
    by_contra! hz
    obtain ⟨y,w,hw⟩ := dualcol l h v hv
    have ho (a) : ∑ i, col t c l x a i * v i = 0 := by
      simp only [col,weighted,sum_mul,mul_assoc]
      rw [sum_comm]
      exact sum_eq_zero fun j _ => by rw [← mul_sum,hz,mul_zero]
    have hn (a) (ha : col t c l x a ≠ 0) : ∑ i, col t c l y a i * v i = 0 := by
      have hb : col t c l x a 0 * col t c l y a 1 - col t c l x a 1 * col t c l y a 0 = 0 :=
        hf x y a
      have hc := ho a
      rw [Fin.sum_univ_two] at hc ⊢
      by_cases hd : col t c l x a 0 = 0
      · have he : col t c l x a 1 ≠ 0 := fun h' => ha (funext fun j => by
          fin_cases j; exact hd; exact h')
        apply mul_left_cancel₀ he
        linear_combination col t c l y a 1 * hc - v 0 * hb
      apply mul_left_cancel₀ hd
      linear_combination col t c l y a 0 * hc + v 1 * hb
    by_cases hw' : col t c l x w = 0
    · have hwu : col t c l x (u+w) ≠ 0 := by
        simpa only [show col t c l x (u+w) = col t c l x u from
          funext fun i => by rw [col_add,hw']; simp] using hu
      have he := hn _ hwu
      simp only [col_add,add_mul,sum_add_distrib,hn _ hu,zero_add] at he
      exact hw he
    exact hw (hn _ hw')
  choose r hr using Highest.passive_basis (fun j i => atBit t (c j) l x i) hs
  have he (j i) : col t c l x (r j) i = if j = i then 1 else 0 := by
    rw [col,weighted]
    exact hr j i
  refine ⟨r,fun y => col t c l y (r 0) 0,by simp [he],he,?_⟩
  intro y w i
  have hz (j) : col t c l x (r j) 0 * col t c l y (r j) 1 -
      col t c l x (r j) 1 * col t c l y (r j) 0 = 0 := hf x y _
  have hx := hz 0
  have hy := hz 1
  have hh := cross l hf x y (r 0) (r 1)
  have h0 := cross l hf x y (r 0) w
  have h1 := cross l hf x y (r 1) w
  simp [he] at hx hy hh h0 h1
  fin_cases i
  · rw [hy,hh] at h1
    simpa using h1.symm
  rw [hx] at h0
  simpa using h0

#print axioms factor
end
end SmithMixed.Flag.Joint.Branch
