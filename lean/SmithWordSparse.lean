import SmithWordAppend

/-! A single high-quality evaluation for each requested precision
suffices. There is no prescribed arithmetic progression, synchronization
of powers between tensors or absolute error bound in this input. -/
namespace SmithMixed.Flag.Joint
open Price Finset Filter Topology
noncomputable section

namespace BlockWord
variable {D C Y : Type} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
    [Fintype D] [DecidableEq D] {d : ℕ} {v : Y → D} {col : Y → C} {q : Law D}

theorem Pattern.sparse (P : Pattern q v col d) (hp : ∀ i, 0 < q.w i)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ B : ℕ in atTop, ∀ (n t : ℕ), B*(t+1) ≤ n →
      ∀ (x : Word n D) (G : Subgroup (Slots n)) (u : ℕ),
      HasBatches v col x G u → n ≤ u * Fintype.card Y + (t+1)*Fintype.card Y →
      ∃ (m : ℕ) (τ : Fin m → Slots n), LeadingWords G x τ ∧
        r^n ≤ (m : ℝ) * (words n q).w x := by
  obtain ⟨s,hrs,hs'⟩ := exists_between hr'
  have hs := hr.trans hrs
  obtain ⟨h,hh,hprob⟩ := P.good hs hs'
  obtain ⟨c,hc,hcle,hp'⟩ := lower hp
  let M := Fintype.card Y
  let C := (d+1)*h*M + M
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hr.le hs.le) ((div_lt_one hs).mpr hrs)
  filter_upwards [eventually_ge_atTop C,
    ht.eventually (gt_mem_nhds (pow_pos hc C))] with B hl he
  intro n t hn x G u hb hu
  let b := (d+1)*h*M + (t+1)*M
  have hcb : b ≤ C*(t+1) := by
    have hh := Nat.le_mul_of_pos_right ((d+1)*h*M) (Nat.succ_pos t)
    dsimp [b,C]
    rw [add_mul _ M,mul_comm M]
    exact Nat.add_le_add_right hh _
  have hx : b ≤ n := hcb.trans ((Nat.mul_le_mul_right _ hl).trans hn)
  have hlo : d*h*M + (t+1)*M ≤ n := (Nat.add_le_add_right
    (Nat.mul_le_mul_right M (Nat.mul_le_mul_right h (Nat.le_succ d))) _).trans hx
  obtain ⟨k,hk,hk'⟩ := trim P.pos hh hlo hu
  have ht' : (r/s)^n ≤ c^b := by
    calc
      _ ≤ (r/s)^(B*(t+1)) := pow_le_pow_of_le_one (by positivity)
        ((div_le_one hs).mpr hrs.le) hn
      _ ≤ (c^C)^(t+1) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) he.le _
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_of_le_one hc.le hcle hcb
  exact (P.scaled hh).weighed (hb.group hk) hc.le hcle hp' hs hs'.le hprob
    (B := b) (by rwa [Fintype.card_prod,Fintype.card_fin]) ht'

theorem sparse_diagram {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hp : ∀ i, 0 < q.w i) {M : ℕ} {m : D → ℕ} (hM : 0 < M) (hm : ∀ i, 0 < m i)
    (hq : ∀ i, (m i : ℝ) = M * q.w i) (hs : ∑ i, m i = M) :
    ∀ᶠ B : ℕ in atTop, ∀ (n t : ℕ), B*(t+1) ≤ n →
      ∀ (x : Word n D) (G : Subgroup (Slots n)), Diagram q t x G →
      ∃ (u : ℕ) (τ : Fin u → Slots n), LeadingWords G x τ ∧
        r^n ≤ (u : ℝ) * (words n q).w x := by
  obtain ⟨d,⟨P⟩⟩ := ferrers hM hs hq
  filter_upwards [P.sparse hp hr hr',eventually_ge_atTop M] with B he hb
  intro n t hn x G hx
  have hl : t*M ≤ n := (Nat.mul_le_mul (Nat.le_succ t) hb).trans ((Nat.mul_comm _ _).le.trans hn)
  let k := n/M - t
  have hk : k+t = n/M := Nat.sub_add_cancel ((Nat.le_div_iff_mul_le hM).mpr hl)
  have ht : (k+t)*M ≤ n := by rw [hk]; exact Nat.div_mul_le_self _ _
  apply he n t hn x G k (hx.batches hm hq ht)
  rw [cells_card,hs,← add_mul,← add_assoc,hk,mul_comm]
  exact (Nat.lt_mul_div_succ n hM).le

#print axioms Pattern.sparse
#print axioms sparse_diagram
end BlockWord

variable {K L E I : Type} [Field K] [Fintype L] [Fintype E]
    {A : L → Type} [∀ l, Fintype (A l)] {t : Chart E A} {c : I → E → K}
    {p : ∀ l, Law (A l)}

/-- For each rate, one finite nonzero evaluation with enough orbit mass. -/
def FiniteDetection (t : Chart E A) (c : I → E → K) (p : ∀ l, Law (A l)) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∃ n : ℕ, 0 < n ∧ AtLength t c p n (r^n)

theorem Detection.finite (h : Detection t c p) : FiniteDetection t c p := by
  obtain ⟨d,hd,hh⟩ := h
  intro r hr hr'
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hh r hr hr')
  exact ⟨(N+1)*d,Nat.mul_pos (Nat.succ_pos _) hd,hN _
    ((Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ hd)) (dvd_mul_left _ _)⟩

theorem FiniteDetection.detection (h : FiniteDetection t c p) : Detection t c p := by
  let a := (1:ℝ)/2
  have ha : 0 < a := by norm_num [a]
  have ha' : a < 1 := by norm_num [a]
  obtain ⟨d,hd,hbase⟩ := h a ha ha'
  refine ⟨d,hd,fun r hr hr' => ?_⟩
  obtain ⟨s,hrs,hs'⟩ := exists_between hr'
  have hs := hr.trans hrs
  obtain ⟨m,hm,hgood⟩ := h s hs hs'
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hr.le hs.le) ((div_lt_one hs).mpr hrs)
  filter_upwards [eventually_ge_atTop ((m+1)*d),
    ht.eventually (gt_mem_nhds (pow_pos ha (m*d)))] with n hn he
  rintro ⟨k,rfl⟩
  have hk : m+1 ≤ k := Nat.le_of_mul_le_mul_right
    (hn.trans_eq (Nat.mul_comm _ _)) hd
  let u := (k-1)/m
  let v := (k-1)%m+1
  have hu : 0 < u := Nat.div_pos (by omega) hm
  have hv : 0 < v := Nat.succ_pos _
  have hv' : v ≤ m := Nat.mod_lt _ hm
  have hsum : d*k = u*d*m + v*d := by
    have hh := Nat.div_add_mod (k-1) m
    have he' : m*u+v = k := by dsimp [u,v]; omega
    calc
      d*k = d*(m*u+v) := congrArg (d * ·) he'.symm
      _ = _ := by ring
  have h1 := hgood.repeat (by positivity) (u*d) (Nat.mul_pos hu hd)
  have h2 := hbase.repeat (by positivity) v hv
  have h3 := h1.append (by positivity) (by positivity) h2
  change AtLength t c p (d*k) _
  rw [← hsum] at h3
  apply h3.weaken
  rw [← pow_mul,← pow_mul,mul_comm m,mul_comm d v]
  have hle : (r/s)^(d*k) ≤ a^(m*d) := he.le
  rw [div_pow] at hle
  exact ((div_le_iff₀ (pow_pos hs _)).mp hle).trans (by
    rw [mul_comm]
    exact mul_le_mul (pow_le_pow_of_le_one hs.le hs'.le (hsum ▸ Nat.le_add_right _ _))
      (pow_le_pow_of_le_one ha.le ha'.le (Nat.mul_le_mul_right _ hv')) (by positivity) (by positivity))

#print axioms Detection.finite
#print axioms FiniteDetection.detection
end
end SmithMixed.Flag.Joint
