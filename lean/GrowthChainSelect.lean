import GrowthChainChoice

/-! Simultaneous near-orthogonality of three lists at the actual low cutoffs. -/
namespace GrowthChain
open Matrix GrowthExact GrowthSpreadNext GrowthFront GrowthRepair GrowthDual Finset
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local notation "M" => Matrix ι ι 𝕜
local notation "U" => Matrix (ι × ι) (ι × ι) 𝕜
local notation "n" => (Fintype.card ι : ℝ)
local notation "r" => (Fintype.card τ : ℝ)
variable (A B C : τ → Matrix ι ι 𝕜)
  (P Q R : Matrix (ι × ι) (ι × ι) 𝕜)
local notation "g" => (fun t => growth (A t) (B t) (C t))
local notation "v" => value A B C P Q R

def Near (A X : M) (η : ℝ) : Prop :=
  applyP P X = X ∧ ‖applyP P (unitFactor A) - X‖ < η

def Selected (c d η : ℝ) (m : ℕ) : Prop :=
  ∃ (t : Fin m → τ) (X Y Z : Fin m → M), ∀ i,
    d+c*g (t i) < v (t i) ∧
    Near P (A (t i)) (X i) η ∧ Near Q (B (t i)) (Y i) η ∧ Near R (C (t i)) (Z i) η ∧
    ∀ j, i < j → t i ≠ t j ∧
      ((X j)ᴴ * X i).trace = 0 ∧ ((Y j)ᴴ * Y i).trace = 0 ∧ ((Z j)ᴴ * Z i).trace = 0

theorem select_aux {k c d η : ℝ} (hk : 0 ≤ k) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hη : 0 < η) (hηc : η ≤ c) (hp : Proj P) (hq : Proj Q) (hr : Proj R)
    (hA : GrowthLow.Cap k (P*factors A B C)) (hB : GrowthLow.Cap k (Q*factors B C A))
    (hC : GrowthLow.Cap k (R*factors C A B)) (m : ℕ)
    (h : 6*k*m < η^2*(score A B C P Q R - d*r - c*(∑ t, g t))) :
    Selected A B C P Q R c d η m := by
  induction m with
  | zero => exact ⟨Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i⟩
  | succ m ih =>
    rw [Nat.cast_succ] at h
    obtain ⟨t,X,Y,Z,hprev⟩ := ih (by linarith)
    let D (i : Fin m × Bool) := if i.2 then X i.1 else unitFactor (A (t i.1))
    let E (i : Fin m × Bool) := Y i.1
    let F (i : Fin m × Bool) := Z i.1
    obtain ⟨s,L,N,H,hL,hN,hH,hpl,hqn,hrh,hkill,hs,ha,hb,hh⟩ :=
      choice A B C P Q R D E F hk hc hd hη hp hq hr hA hB hC (by
        rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul]
        norm_num
        linarith)
    let x := applyP L (unitFactor (A s))
    let y := applyP N (unitFactor (B s))
    let z := applyP H (unitFactor (C s))
    have hx : Near P (A s) x η := ⟨by unfold x; rw [compose,hpl],ha⟩
    have hy : Near Q (B s) y η := ⟨by unfold y; rw [compose,hqn],hb⟩
    have hz : Near R (C s) z η := ⟨by unfold z; rw [compose,hrh],hh⟩
    refine ⟨Fin.cons s t,Fin.cons x X,Fin.cons y Y,Fin.cons z Z,fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · refine ⟨hs,hx,hy,hz,?_⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact fun h => (lt_irrefl _ h).elim
      intro _
      simp only [Fin.cons_zero,Fin.cons_succ]
      have hky := hkill (j,true)
      refine ⟨?_,orth _ hL (X j) _ hky.1,orth _ hN (Y j) _ hky.2.1,orth _ hH (Z j) _ hky.2.2⟩
      intro he
      have hkx : applyP L (unitFactor (A s)) = 0 := by rw [he]; exact (hkill (j,false)).1
      have hu := large A B C P Q R hp hq hr ((le_add_of_nonneg_left hd).trans_lt hs)
      rw [dev,hkx,sub_zero] at ha
      exact hu.not_ge (ha.le.trans hηc)
    · obtain ⟨hv,hx',hy',hz',hij⟩ := hprev i
      refine ⟨by simpa only [Fin.cons_succ] using hv,by simpa only [Fin.cons_succ] using hx',
        by simpa only [Fin.cons_succ] using hy',by simpa only [Fin.cons_succ] using hz',?_⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact fun h => (Fin.not_lt_zero _ h).elim
      · simpa only [Fin.cons_succ,Fin.succ_lt_succ_iff] using hij j

/-- The projections are fixed before the labels are chosen. -/
theorem select_low (hid : ∑ t, term (A t) (B t) (C t) = 1)
    {k c d η : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hη : 0 < η) (hηc : η ≤ c) (hg : (∑ t, g t) ≤ k*(n^2/8)) (m : ℕ)
    (h : 6*k*m < η^2*(5*n^3/8 - d*r - c*(∑ t, g t))) :
    Selected A B C (low A B C k) (low B C A k) (low C A B k) c d η m := by
  obtain ⟨hp,htp,hA,_⟩ := low_spec A B C hk hg
  obtain ⟨hq,htq,hB,_⟩ := low_spec B C A hk (by
    simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using hg)
  obtain ⟨hr,htr,hC,_⟩ := low_spec C A B hk (by
    simpa only [growth,mul_comm,mul_left_comm,mul_assoc] using hg)
  have ht : 5*n^3/8 ≤ score A B C (low A B C k) (low B C A k) (low C A B k) := by
    refine le_trans ?_ (retain A B C _ _ _ hid hp hq hr)
    rw [show 5*n^3/8=n*(5*n^2/8) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [htp,htq,htr]) (by positivity)
  exact select_aux A B C _ _ _ hk.le hc hd hη hηc hp hq hr hA hB hC m
    (h.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub ht le_rfl) le_rfl) (sq_nonneg _)))

theorem select_budget (hid : ∑ t, term (A t) (B t) (C t) = 1)
    {G η : ℝ} (hG : 0 < G) (hg : (∑ t, g t) ≤ G) (hr : 0 < r)
    (hn : 0 < n) (hη : 0 < η) (hηc : η ≤ n^3/(16*G)) (m : ℕ)
    (h : 96*G*m < η^2*n^5) :
    let k := 8*G/n^2
    Selected A B C (low A B C k) (low B C A k) (low C A B k)
      (n^3/(16*G)) (n^3/(16*r)) η m := by
  intro k
  have hk : 0 < k := by unfold k; positivity
  have hg' : (∑ t, g t) ≤ k*(n^2/8) := hg.trans_eq (by unfold k; field_simp)
  refine select_low A B C hid hk (by positivity) (by positivity) hη hηc hg' m ?_
  have h₁ : n^3/(16*G)*(∑ t, g t) ≤ n^3/16 :=
    (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (by field_simp)
  have h₂ : n^3/(16*r)*r = n^3/16 := by field_simp
  have h₃ : 6*k*m < η^2*(n^3/2) := by
    unfold k
    field_simp
    linarith only [h]
  exact h₃.trans_le (mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) (sq_nonneg _))

#print axioms select_low
#print axioms select_budget
end
end GrowthChain
