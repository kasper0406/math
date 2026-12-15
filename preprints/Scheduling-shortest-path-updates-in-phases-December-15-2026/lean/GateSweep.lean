import CycleBase

namespace CycleSSSP.GateSweep
noncomputable section

variable {V : Type} (E : Graph V) (P : Labels V) (h : V → ℕ)
/-- Only use walks with strictly increasing integer heights. -/
inductive Rise : ℕ → V → ℝ → Prop
  | start {x z} : P x z → Rise (h x) x z
  | step {a x y z w} : Rise a x z → E x y w → h x < h y → Rise a y (z+w)

def slot (L a b : ℕ) := a%L + (b-a)

theorem aligned {a b L : ℕ} (u : a ≤ b) : slot L a b % L = b % L := by
  unfold slot
  rw [Nat.mod_add_mod,Nat.add_sub_of_le u]

theorem before {a b c L : ℕ} (u : a ≤ b) (v : b < c) : slot L a b < slot L a c := by
  unfold slot
  omega

theorem two {a b L : ℕ} (pos : 0 < L) (span : b ≤ a+L) :
    slot L a b < 2*L := by
  unfold slot
  have := Nat.mod_lt a pos
  omega

/-- sent x t z means a price at most z has been sent from x by t.
An unchanged, already closed price can count at time zero. -/
structure Trace (L : ℕ) (sent : V → ℕ → ℝ → Prop) : Prop where
  start : ∀ x z, P x z → sent x (h x%L) z
  forward : ∀ x y z w t u, E x y w → t < u → u < 2*L →
    u%L = h y%L → sent x t z → sent y u (z+w)

variable {E P h} {L a : ℕ} {sent : V → ℕ → ℝ → Prop} {x : V} {z : ℝ}

theorem order (p : Rise E P h a x z) : a ≤ h x := by
  induction p with
  | start => exact le_rfl
  | step _ _ b ih => exact ih.trans b.le

theorem reaches (t : Trace E P h L sent) (pos : 0 < L) (p : Rise E P h a x z)
    (span : h x ≤ a+L) : sent x (slot L a (h x)) z := by
  induction p with
  | start s => simpa [slot] using t.start _ _ s
  | step q e b ih =>
    have u := order q
    exact t.forward _ _ _ _ _ _ e (before u b) (two pos span)
      (aligned (u.trans b.le)) (ih (by omega))

theorem optimum (t : Trace E P h L sent) (pos : 0 < L)
    (route : ∃ a, Rise E P h a x z ∧ h x ≤ a+L) :
    ∃ i, i < 2*L ∧ sent x i z := by
  obtain ⟨b,w,s⟩ := route
  exact ⟨_,two pos s,reaches t pos w s⟩

/-- Start at a power of two bounding the input length and double on failure.
A successful trial has no lower bound on its own size. -/
inductive Trials (target b : ℕ) : ℕ → ℕ → Prop
  | start {L : ℕ} : L ≤ 2*b → Trials target b L L
  | again {L work} : Trials target b L work → L < target →
      Trials target b (2*L) (work+2*L)

theorem total {target L work b : ℕ} (p : Trials target b L work) :
    work ≤ 2*L ∧ work ≤ 4*(b+target) := by
  induction p <;> omega

#print axioms aligned
#print axioms before
#print axioms two
#print axioms order
#print axioms reaches
#print axioms optimum
#print axioms total
end
end CycleSSSP.GateSweep
