import GrowthFrontPair

/-! Disjoint pairs with simultaneous correlation and separation. -/
namespace GrowthFront
open Matrix GrowthExact GrowthSpreadNext GrowthEigen Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "r" => (Fintype.card τ : ℝ)
variable (A B C : τ → Matrix ι ι 𝕜)
local notation "γ" => ∑ t, growth (A t) (B t) (C t)

def Good (c d u : ℝ) (J : Finset τ) (t s : τ) : Prop :=
  t ∉ J ∧ s ∉ J ∧ s ≠ t ∧
  ∃ P Q R : U, Proj P ∧ Proj Q ∧ Proj R ∧
    3*n^2/4 ≤ RCLike.re P.trace ∧ 3*n^2/4 ≤ RCLike.re Q.trace ∧
    3*n^2/4 ≤ RCLike.re R.trace ∧
    (∀ i ∈ J, applyP P (A i) = 0 ∧ applyP Q (B i) = 0 ∧ applyP R (C i) = 0) ∧
    let X := applyP P (A t)
    let Y := applyP Q (B t)
    let Z := applyP R (C t)
    d + c*growth (A t) (B t) (C t) < RCLike.re (term X Y Z).trace ∧
    c*‖A t‖ < ‖X‖ ∧ c*‖B t‖ < ‖Y‖ ∧ c*‖C t‖ < ‖Z‖ ∧
    (∃ z ∈ nz (lift (X*Y*Z)), c^2*d < z.re) ∧
    hit (unitFactor X) (unitFactor Y) (unitFactor Z) (A s) (B s) (C s) < 0 ∧
    u < corr (unitFactor X) (A s) ∧ u < corr (unitFactor Y) (B s) ∧
    u < corr (unitFactor Z) (C s)

variable (hid : ∑ t, term (A t) (B t) (C t) = 1)
  {k c d u : ℝ} (hk : 0 ≤ k) (hc : 0 ≤ c) (hu : 0 ≤ u)
  (hg : (∑ t, growth (A t) (B t) (C t)) ≤ k*((Fintype.card ι:ℝ)^2/8)) (hd : 1+3*u*k ≤ d)
  (hs : d*(Fintype.card τ:ℝ)+c*(∑ t, growth (A t) (B t) (C t)) < (Fintype.card ι:ℝ)^3/4)

include hid hk hc hu hg hd hs in
theorem pick (J : Finset τ) (hj : (J.card:ℝ) ≤ n^2/8) :
    ∃ t s, Good A B C c d u J t s := by
  obtain ⟨P,hp,htp,hjp,hA⟩ := clip A B C J hk (by positivity) hg
  obtain ⟨Q,hq,htq,hjq,hB⟩ := clip B C A J hk (by positivity : 0 ≤ n^2/8)
    (by simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using hg)
  obtain ⟨R,hr,htr,hjr,hC⟩ := clip C A B J hk (by positivity : 0 ≤ n^2/8)
    (by simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using hg)
  have hsum : d*r+c*γ < n*(RCLike.re P.trace + RCLike.re Q.trace + RCLike.re R.trace - 2*n^2) := by
    refine hs.trans_le ?_
    rw [show n^3/4=n*(n^2/4) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [htp,htq,htr,hj]) (by positivity)
  obtain ⟨t,ht,ha,hb,hc',hz⟩ := step A B C P Q R hid hp hq hr hc
    ((show 0 ≤ 1+3*u*k by positivity).trans hd) hsum
  have ht' : 1+3*u*k < growth (applyP P (A t)) (applyP Q (B t)) (applyP R (C t)) := by
    have hh := ht.trans_le (GrowthCut.tri _ _ _)
    exact (hd.trans (le_add_of_nonneg_right (by unfold growth; positivity))).trans_lt hh
  obtain ⟨s,hne,hneg,hx,hy,hw⟩ := partner A B C P Q R hid hp hq hr hu hA hB hC t ht'
  refine ⟨t,s,?_,?_,hne,P,Q,R,hp,hq,hr,by linarith only [htp,hj],by linarith only [htq,hj],
    by linarith only [htr,hj],fun i hi => ⟨hjp i hi,hjq i hi,hjr i hi⟩,
    ht,ha,hb,hc',hz,hneg,hx,hy,hw⟩
  · intro h
    rw [hjp _ h,norm_zero] at ha
    exact ha.not_ge (mul_nonneg hc (norm_nonneg _))
  · intro h
    rw [hit_eq,compression _ hp _ _ (fixed P hp _),hjp _ h,Matrix.mul_zero,trace_zero,zero_mul,
      star_zero,map_zero] at hneg
    exact (lt_irrefl _ hneg)


include hid hk hc hu hg hd hs in
/-- A matching of any requested size through n²/16. Read the pairs
from right to left. At each step J includes all earlier endpoints. -/
theorem matching (m : ℕ) (hm : 16*(m:ℝ) ≤ n^2) :
    ∃ t s : Fin m → τ, ∀ i, ∃ J : Finset τ,
      (∀ j, i < j → t j ∈ J ∧ s j ∈ J) ∧ Good A B C c d u J (t i) (s i) := by
  classical
  induction m with
  | zero => exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i⟩
  | succ m ih =>
    rw [Nat.cast_succ] at hm
    obtain ⟨t,s,h⟩ := ih (by linarith)
    let J := univ.image t ∪ univ.image s
    have hj : (J.card:ℝ) ≤ n^2/8 := by
      have hh : J.card ≤ m+m := by
        simpa only [card_univ,Fintype.card_fin] using
          (card_union_le (univ.image t) (univ.image s)).trans
            (Nat.add_le_add (card_image_le) (card_image_le))
      have hc' : (J.card:ℝ) ≤ (m:ℝ)+m := by exact_mod_cast hh
      linarith
    obtain ⟨a,b,hab⟩ := pick A B C hid hk hc hu hg hd hs J hj
    refine ⟨Fin.cons a t,Fin.cons b s,?_⟩
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · refine ⟨J,?_,hab⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact fun h => (lt_irrefl _ h).elim
      · intro _
        simp only [Fin.cons_succ]
        exact ⟨mem_union_left _ (mem_image_of_mem t (mem_univ j)),
          mem_union_right _ (mem_image_of_mem s (mem_univ j))⟩
    · obtain ⟨L,hL,hg'⟩ := h i
      refine ⟨L,?_,by simpa only [Fin.cons_succ] using hg'⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact fun h => (Fin.not_lt_zero _ h).elim
      · simpa only [Fin.cons_succ,Fin.succ_lt_succ_iff] using hL j

#print axioms pick
#print axioms matching
end
end GrowthFront
