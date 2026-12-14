import GrowthBatchIterate

/-! Any eventual square lower bound of monomial form transfers to
independent copies, with both prices divided by the number of copies.
A conditional growth bound also transfers under strict rank slack. -/
namespace GrowthBatch
noncomputable section

variable {𝕜 : Type} [RCLike 𝕜] {n m r : ℕ} {g : ℝ}

private theorem squeeze_power {x y h : ℝ} (hy : 0 < y) (hh : 0 ≤ h) (hxy : y < x) :
    ∃ d : ℕ, ∀ L k : ℕ, 0 < k → d*k ≤ L → y^L * h^k < x^L := by
  have hw : 1 < x/y := (one_lt_div hy).mpr hxy
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt h hw
  refine ⟨d,fun L k hk hL => ?_⟩
  have he := pow_lt_pow_left₀ hd hh hk.ne'
  rw [← pow_mul] at he
  have hf := he.trans_le (pow_le_pow_right₀ hw.le hL)
  rw [div_pow,lt_div_iff₀ (pow_pos hy _),mul_comm] at hf
  exact hf

private theorem comm_pow {x : ℝ} (hx : 0 ≤ x) (t : ℕ) (b : ℝ) :
    (x^t)^b = (x^b)^t := by
  rw [← Real.rpow_natCast_mul hx,← Real.rpow_mul_natCast hx,mul_comm]

/-- Every requested scale and every linear exponent overhead can be
handled by some member of the exact square family. -/
theorem Simultaneous.large (h : Simultaneous 𝕜 n m r g) (hn : 1 < n) (hm : 0 < m)
    (N d : ℕ) :
    ∃ L s k : ℕ, 0 < L ∧ 0 < k ∧ d*k ≤ L ∧ N ≤ n^L ∧
      (s:ℝ) ≤ ((r:ℝ)/m)^L * (m:ℝ)^k ∧ Feasible 𝕜 (n^L) s ((g/m)^L) := by
  let k := N + 2*d
  obtain ⟨j,L,_,hL,hp,hf⟩ := h k
  have hk : (k+1)*2 ≤ (k+1)*(k+2) := Nat.mul_le_mul_left _ (by omega)
  have hl : k+1 ≤ L := by omega
  have hN : N ≤ n^L := by
    have hu : L < 2^L := Nat.lt_two_pow_self
    exact (show N ≤ L by unfold k at hl; omega).trans
      (hu.le.trans (Nat.pow_le_pow_left hn L))
  have hd : (k+1)*(2*d) ≤ (k+1)*(k+2) := Nat.mul_le_mul_left _ (by unfold k; omega)
  refine ⟨L,r^j,k+1,by omega,by omega,by nlinarith,hN,?_,hf⟩
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact_mod_cast hp

/-- If all large square algorithms obey a monomial inequality, it
holds without its leading constant on the normalized finite prices. -/
theorem Simultaneous.monomial (h : Simultaneous 𝕜 n m r g)
    (hn : 1 < n) (hm : 0 < m) (hr : 0 < r) (hg : 0 < g)
    (N : ℕ) (a b c C : ℝ) (ha : 0 ≤ a)
    (bound : ∀ (u s : ℕ) (G : ℝ), N ≤ u → 0 < G → Feasible 𝕜 u s G →
      (u:ℝ)^c ≤ C * ((s:ℝ)^a * G^b)) :
    (n:ℝ)^c ≤ ((r:ℝ)/m)^a * (g/m)^b := by
  by_contra! hbad
  have hu : 0 < ((r:ℝ)/m)^a * (g/m)^b := by positivity
  obtain ⟨d,hd⟩ := squeeze_power hu
    (show 0 ≤ max 1 C * (m:ℝ)^a by positivity) hbad
  obtain ⟨L,s,k,hL,hk,hdk,hN,hp,hf⟩ := h.large hn hm N d
  have he := bound _ _ _ hN (by positivity) hf
  rw [Nat.cast_pow,comm_pow (by positivity) L c,comm_pow (by positivity) L b] at he
  have hs := Real.rpow_le_rpow (by positivity) hp ha
  rw [Real.mul_rpow (by positivity) (by positivity),comm_pow (by positivity) L a,
    comm_pow (by positivity) k a] at hs
  have hh : C ≤ (max 1 C)^k := by
    have hw := pow_le_pow_right₀ (show 1 ≤ max 1 C from le_max_left _ _) hk
    rw [pow_one] at hw
    exact (le_max_right _ _).trans hw
  apply (not_le.mpr (hd L k hk hdk))
  refine he.trans ?_
  calc
    _ ≤ (max 1 C)^k * ((((r:ℝ)/m)^a)^L * ((m:ℝ)^a)^k * ((g/m)^b)^L) :=
      mul_le_mul hh (mul_le_mul_of_nonneg_right hs (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow,mul_pow]; ring

/-- Square growth lower bounds under a rank exponent cap transfer as
long as the normalized finite rank is strictly below that cap. -/
theorem Simultaneous.threshold (h : Simultaneous 𝕜 n m r g)
    (hn : 1 < n) (hm : 0 < m) (hr : 0 < r) (hg : 0 < g)
    (N : ℕ) (a b : ℝ)
    (bound : ∀ (u s : ℕ) (G : ℝ), N ≤ u → 0 < G → Feasible 𝕜 u s G →
      (s:ℝ) ≤ (u:ℝ)^a → (u:ℝ)^b ≤ G)
    (hp : (r:ℝ)/m < (n:ℝ)^a) : (n:ℝ)^b ≤ g/m := by
  obtain ⟨d,hd⟩ := squeeze_power (show 0 < (r:ℝ)/m by positivity)
    (show 0 ≤ (m:ℝ) by positivity) hp
  obtain ⟨L,s,k,hL,hk,hdk,hN,hq,hf⟩ := h.large hn hm N d
  have he := bound _ _ _ hN (by positivity) hf
  rw [Nat.cast_pow,comm_pow (by positivity) L a,comm_pow (by positivity) L b] at he
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hL.ne').mp
    (he (hq.trans (hd L k hk hdk).le))

#print axioms Simultaneous.monomial
#print axioms Simultaneous.threshold
end
end GrowthBatch
