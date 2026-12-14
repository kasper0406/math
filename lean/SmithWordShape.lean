import SmithWordRate

/-! Regular slots of suffix minors form a Ferrers diagram. A one-sided
row count bound suffices to find large repeated patterns. -/
namespace SmithMixed.Flag.Joint.BlockWord
open Price Finset Filter Topology
noncomputable section

variable {D : Type} [Fintype D] [DecidableEq D] {n M B k : ℕ}
    {G : Subgroup (Slots n)} {x : Word n D} {q : Law D} {m : D → ℕ}

abbrev Cells (m : D → ℕ) := Σ i, Fin (m i)

def column (m : D → ℕ) (a : Cells m) : Fin (∑ i, m i) :=
  ⟨a.2.val,lt_of_lt_of_le a.2.isLt (single_le_sum (f := m)
    (fun _ _ => Nat.zero_le _) (mem_univ a.1))⟩

omit [DecidableEq D] in
theorem cells_card (m : D → ℕ) : Fintype.card (Cells m) = ∑ i, m i := by
  simp [Cells,Fintype.card_sigma]

theorem ferrers (hM : 0 < M) (hm : ∑ i, m i = M)
    (hq : ∀ i, (m i : ℝ) = M * q.w i) :
    ∃ d, Nonempty (Pattern q (Sigma.fst (β := fun i => Fin (m i))) (column m) d) := by
  classical
  obtain ⟨f,hi,ho⟩ := refine_order (fun i => -(m i : ℝ))
  have hc : Fintype.card (Cells m) = M := (cells_card _).trans hm
  refine ⟨univ.sup f + 1,⟨⟨f,hi,fun i => Nat.lt_succ_of_le (le_sup (mem_univ i)),
    ⟨?_,?_⟩,?_,hc.symm ▸ hM⟩⟩⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ h h'
    change i = j at h'
    subst j
    have he := congrArg Fin.val h
    exact congrArg (Sigma.mk i) (Fin.ext he)
  · rintro ⟨i,a⟩ j h
    have hh : m i ≤ m j := by
      by_contra! h'
      have hl := ho i j (neg_lt_neg (Nat.cast_lt.mpr h'))
      exact (Nat.cast_lt.mpr hl : (f i : ℝ) < f j).not_ge h.le
    exact ⟨⟨j,⟨a.val,lt_of_lt_of_le a.isLt hh⟩⟩,rfl,rfl⟩
  · intro i
    change (Fintype.card (Cells m) : ℝ) * q.w i =
      (Fintype.card {a : Cells m // a.1 = i} : ℝ)
    rw [Fintype.card_congr (Equiv.sigmaSubtype (β := fun i => Fin (m i)) i),
      Fintype.card_fin,hc,hq]

/-- Row and column data of the signed evaluation. Additional slots or
extra symmetries can be present. No upper estimate on the widths is needed. -/
def Diagram (q : Law D) (B : ℕ) (x : Word n D) (G : Subgroup (Slots n)) : Prop :=
  ∃ (w : D → ℕ) (e : Cells w ↪ Fin n),
    (∀ i, n * q.w i ≤ (w i : ℝ) + B) ∧ (∀ a, x (e a) = a.1) ∧
    ∀ a b, a.2.val = b.2.val → Equiv.swap (e a) (e b) ∈ G

def pack {w : D → ℕ} (h : ∀ i, m i*k ≤ w i) : Fin k × Cells m ↪ Cells w where
  toFun a := ⟨a.2.1,Fin.castLE (h _) (finProdFinEquiv (a.2.2,a.1))⟩
  inj' := by
    rintro ⟨i,j,a⟩ ⟨u,v,b⟩ he
    have hh : j = v := congrArg Sigma.fst he
    subst v
    have ht : finProdFinEquiv (a,i) = finProdFinEquiv (b,u) :=
      Fin.ext (congrArg (fun z : Cells w => z.2.val) he)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective ht)
    rfl

omit [DecidableEq D] in
theorem Diagram.batches (H : Diagram q B x G)
    (hm : ∀ i, 0 < m i) (hq : ∀ i, (m i : ℝ) = M * q.w i)
    (hn : (k+B)*M ≤ n) :
    HasBatches (Sigma.fst (β := fun i => Fin (m i))) (column m) x G k := by
  obtain ⟨w,e,hw,he,hg⟩ := H
  have hh (i : D) : m i*k ≤ w i := by
    have ht : ((k:ℝ) + B) * M ≤ n := by exact_mod_cast hn
    have hr := mul_le_mul_of_nonneg_right ht (q.nn i)
    rw [mul_assoc,← hq] at hr
    have ha : (1:ℝ) ≤ m i := by exact_mod_cast hm i
    have hb := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) B)
    have h' : (m i : ℝ) * k ≤ w i := by nlinarith [hw i]
    exact_mod_cast h'
  refine ⟨(pack hh).trans e,fun i a => he _,fun i a b hab => hg _ _ ?_⟩
  have he' : a.2.val = b.2.val := congrArg Fin.val hab
  exact congrArg (fun r : ℕ => i.val + k*r) he'


theorem eventual_diagram (B : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hp : ∀ i, 0 < q.w i) (hM : 0 < M) (hm : ∀ i, 0 < m i)
    (hq : ∀ i, (m i : ℝ) = M * q.w i) (hs : ∑ i, m i = M) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : Word n D) (G : Subgroup (Slots n)), Diagram q B x G →
      ∃ (u : ℕ) (τ : Fin u → Slots n), LeadingWords G x τ ∧
        r^n ≤ (u : ℝ) * (words n q).w x := by
  obtain ⟨d,⟨P⟩⟩ := ferrers hM hs hq
  filter_upwards [P.eventually hp hr hr' ((B+1)*M),eventually_ge_atTop (B*M)] with n he hn
  intro x G hx
  let k := n/M - B
  have hk : k+B = n/M := Nat.sub_add_cancel ((Nat.le_div_iff_mul_le hM).mpr hn)
  have ht : (k+B)*M ≤ n := by rw [hk]; exact Nat.div_mul_le_self _ _
  apply he x G k (hx.batches hm hq ht)
  rw [cells_card,hs,← add_mul,← add_assoc,hk,mul_comm]
  exact (Nat.lt_mul_div_succ n hM).le

#print axioms ferrers
#print axioms Diagram.batches
#print axioms eventual_diagram
end
end SmithMixed.Flag.Joint.BlockWord
