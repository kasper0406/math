import SmithInsideMinor

/-! Redistribute all separation charges to leaves, while the central
probe always separates the second summand. -/
namespace SmithMixed.Flag.Joint.Inside
open Price Matrix Finset Bridge Branch Biased Wide Skew
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {x y : L → Bit → K} {o j : L}

def light (t : ℝ) (h : 0 ≤ t) (h' : t ≤ 1) : Law Bit where
  w := ![t,1-t]
  nn := by intro i; fin_cases i; exact h; exact sub_nonneg.mpr h'
  total := by simp [Fin.sum_univ_two]

theorem reweight {A : Type} [Fintype A] {q : Law A} {r : Law Bit}
    (h : Separated r q) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (har : a ≤ r.w 0)
    (hr : r.w 0 ≤ r.w 1) :
    ∃ k : Law Bit, Separated k q ∧ k.w 0 ≤ k.w 1 ∧
      (1-a+b)*k.w 0 = b ∧ (1-a+b)*k.w 1 = 1-a := by
  have ha : a < 1 := by linarith only [har,hr,bit_total r]
  have hd : 0 < 1-a+b := by linarith only [ha,hb]
  let t := b/(1-a+b)
  have ht : t ≤ a := (div_le_iff₀ hd).mpr (by
    linarith only [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr ha.le)])
  let k := light t (div_nonneg hb hd.le) (ht.trans ha.le)
  have ht0 : k.w 0 ≤ r.w 0 := ht.trans har
  have ht1 : r.w 1 ≤ k.w 1 := by linarith only [ht0,bit_total r,bit_total k]
  have hk : (1-a+b)*k.w 0 = b := mul_div_cancel₀ _ hd.ne'
  refine ⟨k,fun i j => ?_,ht0.trans (hr.trans ht1),hk,?_⟩
  · exact (mul_le_mul_of_nonneg_right ht0 (q.nn i)).trans ((h i j).trans
      (mul_le_mul_of_nonneg_right ht1 (q.nn j)))
  linarith only [hk,congrArg (fun z => (1-a+b)*z) (bit_total k)]

variable {A : Type} [Fintype A] [DecidableEq A] {u v : Bit → K}
    {M : Matrix (Bit × A) (Bit × A) K} {t : Law A} {r : Law Bit}

theorem leaf {a : ℝ} {e : Law Bit} (h : Separated r t)
    (he : e.w 0 ≤ a) (har : a ≤ r.w 0) (hr : r.w 0 ≤ r.w 1)
    (hxy : Good e u v) (hyx : u 1 ≠ 0) (hy : v 1 ≠ 0)
    (hm : M.det ≠ 0 ∧ ∀ i j,M i j ≠ 0 → Bridge.key Fin.val t i ≤ Bridge.key Fin.val t j)
    (z : Bit × A → ℝ) :
    ∃ P S R : Probe A K, Works M z t u P ∧ P.line M v = 0 ∧ Works M z t u S ∧
      Works M z t v R ∧ e.w 0 * P.fee t + (a-e.w 0) * S.fee t +
        (1-a)*R.fee t ≤ (e.prod t).mean z := by
  obtain ⟨k,hk,hko,h0,h1⟩ := reweight h (e.nn 0) he har hr
  obtain ⟨P,R,hp,hkill,hq,hE⟩ := Skew.split (adapted hm.1 hm.2 hk)
    (show Good k u v from ⟨hxy.1,Or.inr hy,hko⟩) z
  let k' := light 0 le_rfl zero_le_one
  have hs : Separated k' t := by intro i j; simp [k',light,t.nn j]
  have hi : Good k' v u := by
    refine ⟨fun hz => hxy.1 ?_,Or.inr hyx,?_⟩
    · linear_combination -hz
    simp [k',light]
  obtain ⟨_,S,_,_,hS,hF⟩ := Skew.split (adapted hm.1 hm.2 hs) hi z
  refine ⟨P,S,R,hp,hkill,hS,hq,?_⟩
  rw [Law.prod_mean,Law.mean,Fin.sum_univ_two] at hE hF ⊢
  simp [k',light] at hF
  have hpos : 0 ≤ 1-a+e.w 0 := by linarith only [har,hr,bit_total r,e.nn 0]
  have hx := mul_le_mul_of_nonneg_left hE hpos
  simp only [mul_add,← mul_assoc,h0,h1] at hx
  rw [show e.w 1 = 1-e.w 0 by linarith only [bit_total e]]
  linarith only [hx,mul_le_mul_of_nonneg_left hF (sub_nonneg.mpr he)]

#print axioms reweight
#print axioms leaf
end
end SmithMixed.Flag.Joint.Inside
