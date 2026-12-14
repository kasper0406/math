import GrowthHeavyPrune

/-! A weighted-tail obstruction for independent exact real algorithms.
The exceptional packet adds a term of order n³ to the growth while the
additional label count remains quadratic. -/
namespace GrowthHeavy
open Matrix GrowthSpectral GrowthDual Finset GrowthEmbed GrowthExact
open scoped Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

omit [DecidableEq ι] in
theorem packet_mass (h : Option ι) :
    ∑ a : Bool, ∑ b : Bool, w ι (some (h,a,b)) () = K h / q h := by
  simp only [Fintype.sum_bool,w,Matrix.of_apply]
  have hp := q_pos h
  field_simp
  ring

omit [DecidableEq ι] in
theorem heavy_mass :
    K (none : Option ι) / q (none : Option ι) ≤ n ι ^ 3 + 3*n ι := by
  let h : Option ι := none
  let a := 1+d h^2
  have ha : 1 ≤ a := by unfold a; nlinarith
  have ha' : 0 < a := by linarith
  have hs : Real.sqrt (a^3) ≤ a^2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (sq_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity),← pow_mul]
    exact pow_le_pow_right₀ ha (by decide)
  have he : a^2 ≤ 1 + 3*d h^2 := by
    have hu : d h^2 ≤ 1 := by nlinarith only [d_pos h,d_le h]
    unfold a
    nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (d h))]
  have hn : 0 < n ι := by unfold n; positivity
  change n ι ^ 3 / (Real.sqrt (a^3))⁻¹ ≤ _
  rw [div_inv_eq_mul]
  refine (mul_le_mul_of_nonneg_left (hs.trans he) (by positivity : 0 ≤ n ι ^ 3)).trans_eq ?_
  change n ι ^ 3 * (1 + 3*((n ι)⁻¹)^2) = _
  field_simp

omit [DecidableEq ι] in
theorem signs_cost :
    ∑ t, w ι t () ≤ 2*n ι ^ 3 + 8*n ι := by
  have ho : ∑ i : ι, K (some i) / q (some i) ≤ (Fintype.card ι : ℝ) * 4 := by
    rw [← nsmul_eq_mul,← card_univ,← sum_const]
    apply sum_le_sum
    intro i _
    rw [div_le_iff₀ (q_pos _)]
    change (1:ℝ) ≤ 4*q (some i)
    linarith only [(q_bounds (some i)).1]
  rw [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_option]
  simp only [Fintype.sum_prod_type,packet_mass]
  change n ι ^ 3 + (Fintype.card ι : ℝ) - 1 + _ ≤ _
  have hn : (Fintype.card ι : ℝ) ≤ n ι := by unfold n; linarith
  linarith only [ho,heavy_mass (ι:=ι),hn]

variable (A B C : τ → Mat (Option ι))

theorem cost :
    ∑ t, ‖A' A t‖ * ‖B' B t‖ * ‖C' C t‖ ≤
      (∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) + 2*n ι ^ 3 + n ι ^ 2 + 7*n ι := by
  have hm : ∑ t, ‖mask (A t)‖ * ‖B t‖ * ‖C t‖ ≤ ∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖ := by
    refine sum_le_sum fun t _ => ?_
    gcongr
    exact mask_norm _
  have hn : Fintype.card (Side ι) ≤ Fintype.card (Side ι)^2 :=
    Nat.le_self_pow (by decide) _
  have ht (t : Labels ι) : ‖sa t‖ * ‖sb t‖ * ‖sc t‖ = w ι t () := sign_growth t
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [A',B',C',Sum.elim_inl,Sum.elim_inr,ht,
    oa,ob,oc,GrowthEmbed.unit_norm,sum_const,card_univ,nsmul_eq_mul,mul_one,card_off,
    Nat.cast_sub hn,Nat.cast_pow,n_card]
  linarith only [hm,signs_cost (ι:=ι)]

variable [DecidableEq τ]

/-- At every cutoff with 1024 ≤ (n−2)s and s ≤ 1/8 the weighted
exceptional tail exceeds n³/4, even after imposing real linear
independence. Substitute s = 2R/n³ for the proposed spectral test. -/
theorem independent_weighted (hid : ∑ t, term (A t) (B t) (C t) = 1)
    (hr : 1 ≤ (Fintype.card ι : ℝ)) :
    ∃ (J : Finset (Full (Option ι) τ)) (P Q U : J → Mat (Option ι)),
      Fintype.card J + 3 ≤ Fintype.card τ + Fintype.card (Side ι)^2 +
        3*Fintype.card (Side ι) ∧
      (∑ i, ‖P i‖ * ‖Q i‖ * ‖U i‖) ≤
        (∑ t, ‖A t‖ * ‖B t‖ * ‖C t‖) + 2*n ι ^ 3 + n ι ^ 2 + 7*n ι ∧
      (∑ i, term (P i) (Q i) (U i)) = 1 ∧
      (∀ i, 0 < weights P Q U i) ∧
      LinearIndependent ℝ (fun i => atom (P i) (Q i) (U i)) ∧
      LinearIndependent ℝ (fun i => term (P i) (Q i) (U i)) ∧
      ∃ j : J, weights P Q U j = n ι ^ 3 + n ι - 3 ∧
        ∀ [DecidableEq J] (s L : ℝ), 1024 ≤ (n ι - 2)*s → s ≤ 1/8 → 8 ≤ L →
          1/2 ≤ filtered P Q U s j () ∧
          n ι ^ 3 / 4 < ∑ t, weights P Q U t * max
            (RCLike.re (filtered P Q U s t ()) - 1/L) 0 := by
  obtain ⟨J,P,Q,U,hd,he,hc,hp,hi,hat,hl⟩ :=
    GrowthPrune.formula _ _ _ (exact_full A B C hid)
  obtain ⟨h0,hw⟩ := signs_weights A B C J P Q U he hat none
  let j : J := ⟨Sum.inl none,h0⟩
  have hw' : weights P Q U j = n ι ^ 3 + n ι - 3 := by
    change weights P Q U ⟨Sum.inl none,h0⟩ = _
    rw [hw]
    change n ι ^ 3 + (Fintype.card ι : ℝ) - 1 = _
    unfold n
    ring
  refine ⟨J,P,Q,U,?_,hc.trans (cost A B C),he,hp,hi,hl,j,hw',?_⟩
  · have hh := GrowthEmbed.count (Option ι) τ
    exact (Nat.add_le_add_right hd 3).trans_eq hh
  intro inst s L hbig hsmall hL
  obtain ⟨k,hk,hsp⟩ := spike_survives A B C J P Q U he hat
  have hn : n ι - 2 = Fintype.card ι := by unfold n; ring
  rw [hn] at hbig
  have hr' : 0 < (Fintype.card ι : ℝ) := by linarith
  have hs : 0 < s := by
    by_contra! h
    linarith only [hbig,mul_nonpos_of_nonneg_of_nonpos hr'.le h]
  have hpeak : 1/2 ≤ filtered P Q U s j () := by
    rw [← show k = j from Subtype.ext hk]
    exact hsp s hr' hs hbig hsmall
  refine ⟨hpeak,?_⟩
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun t => weights P Q U t * max
    (RCLike.re (filtered P Q U s t ()) - 1/L) 0)
    (fun t _ => mul_nonneg (hp t).le (le_max_right _ _)) (mem_univ j))
  have hL' : 1/L ≤ 1/8 := by gcongr
  have ha : 3/8 ≤ max (RCLike.re (filtered P Q U s j ()) - 1/L) 0 := by
    refine le_trans ?_ (le_max_left _ _)
    change 3/8 ≤ filtered P Q U s j () - 1/L
    linarith only [hpeak,hL']
  have hu : n ι ^ 3 ≤ weights P Q U j := by linarith only [hr,hn,hw']
  have hpos : 0 < n ι ^ 3 := by unfold n; positivity
  exact lt_of_lt_of_le (by linarith only [hpos] : n ι ^ 3/4 < n ι ^ 3 * (3/8))
    (mul_le_mul hu ha (by norm_num) (hp j).le)

#print axioms cost
#print axioms independent_weighted
end
end GrowthHeavy
