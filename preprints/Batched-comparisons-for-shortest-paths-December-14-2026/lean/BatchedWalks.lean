import BatchedRounds

/-! Interpretation of the hard distance expression by ordinary weighted walks.
A forward witness and a monotone potential certify both orientations. -/
noncomputable section
namespace Batches
variable {E F : Type} {b : ℕ}

structure Net (E : Type) where
  V : Type
  fv : Fintype V
  s : V
  t : V
  u : E → V
  v : E → V

attribute [instance] Net.fv

namespace Net
variable (G : Net E)

inductive Walk (w : Vec E) (rev : Bool) : G.V → G.V → ℝ → Prop where
  | stay (x) : Walk w rev x x 0
  | edge (e) : Walk w rev (G.u e) (G.v e) (w e)
  | back (e) : rev = true → Walk w rev (G.v e) (G.u e) (w e)
  | cat {x y z a c} : Walk w rev x y a → Walk w rev y z c → Walk w rev x z (a+c)

def Exact (w : Vec E) (rev : Bool) (d : ℝ) : Prop :=
  G.Walk w rev G.s G.t d ∧ ∀ l, G.Walk w rev G.s G.t l → d ≤ l

def Cert (w : Vec E) (d : ℝ) : Prop :=
  G.Walk w false G.s G.t d ∧ ∃ p : G.V → ℝ, p G.t = p G.s + d ∧
    ∀ e, p (G.u e) ≤ p (G.v e) ∧ p (G.v e) ≤ p (G.u e) + w e

theorem lift_walk {H : Net F} {w : Vec E} {W : Vec F} {x y l} {rev : Bool}
    (j : G.V → H.V)
    (h : ∀ e, H.Walk W rev (j (G.u e)) (j (G.v e)) (w e))
    (p : G.Walk w false x y l) : H.Walk W rev (j x) (j y) l := by
  generalize he : false = r at p
  induction p with
  | stay => exact .stay _
  | edge => exact h _
  | back _ hr => simp [hr] at he
  | cat _ _ ha hb => exact .cat ha hb

theorem cert_exact {w : Vec E} {d : ℝ} (h : G.Cert w d) (rev : Bool) :
    G.Exact w rev d := by
  obtain ⟨p, f,eq,hf⟩ := h
  refine ⟨G.lift_walk (H := G) id (fun e => .edge e) p,?_⟩
  have bound : ∀ {x y l}, G.Walk w rev x y l → f y ≤ f x + l := by
    intro x y l walk
    induction walk with
    | stay => simp
    | edge e => exact (hf e).2
    | back e => linarith [(hf e).1, (hf e).2]
    | cat => linarith
  intro l walk
  linarith [bound walk]

def Bare : Prop := G.s ≠ G.t ∧ ∀ e, G.u e ≠ G.v e

def Simple : Prop := G.Bare ∧
  ∀ e f, ((G.u e = G.u f ∧ G.v e = G.v f) ∨ (G.u e = G.v f ∧ G.v e = G.u f)) → e = f

def station (b : ℕ) (e : E) (i : ℕ) : G.V ⊕ (E × Fin b) :=
  if i = 0 then .inl (G.u e) else if h : i < b then .inr (e,⟨i,h⟩) else .inl (G.v e)

variable [Fintype E]

def expand (b : ℕ) : Net (Row b E) where
  V := G.V ⊕ (E × Fin b)
  fv := by classical exact inferInstance
  s := .inl G.s
  t := .inl G.t
  u a := G.station b a.1 a.2.1
  v a := G.station b a.1 (a.2.1.val + 1)

theorem expand_bare (hg : G.Bare) : (G.expand b).Bare := by
  refine ⟨fun h => hg.1 (Sum.inl.inj h),?_⟩
  rintro ⟨e,i,j⟩
  change G.station b e i.val ≠ G.station b e (i.val+1)
  have he := hg.2 e
  simp only [station, i.isLt, ↓reduceDIte, Nat.succ_ne_zero, ↓reduceIte]
  split <;> split <;> simp [he,Fin.ext_iff]

def pref (w : Vec (Row b E)) (e : E) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, if h : j < b then
    min (w (e,⟨j,h⟩,false)) (w (e,⟨j,h⟩,true)) else 0

omit [Fintype E] in
theorem pref_full (w : Vec (Row b E)) (e : E) : pref w e b = compress w e := by
  simp only [pref, compress, Finset.sum_fin_eq_sum_range]

omit [Fintype E] in
theorem pref_step (w : Vec (Row b E)) (e : E) (i : Fin b) :
    pref w e (i.val+1) = pref w e i.val + min (w (e,i,false)) (w (e,i,true)) := by
  simp [pref,Finset.sum_range_succ,i.isLt]

theorem expand_edge (hb : 0 < b) (w : Vec (Row b E)) (e : E) :
    (G.expand b).Walk w false (.inl (G.u e)) (.inl (G.v e)) (compress w e) := by
  have aux (i : ℕ) (hi : i ≤ b) :
      (G.expand b).Walk w false (.inl (G.u e)) (G.station b e i) (pref w e i) := by
    induction i with
    | zero =>
      simp only [station, ↓reduceIte, pref, Finset.range_zero, Finset.sum_empty]
      exact .stay _
    | succ i ih =>
      let k : Fin b := ⟨i,hi⟩
      rw [pref_step w e k]
      apply Walk.cat (ih (by omega))
      rcases le_total (w (e,k,false)) (w (e,k,true)) with a|a
      · rw [min_eq_left a]
        exact .edge (e,k,false)
      · rw [min_eq_right a]
        exact .edge (e,k,true)
  simpa [station,hb.ne',pref_full] using aux b le_rfl

theorem band {u v l c : ℝ} (hc : 0 ≤ c) :
    min v (u + l) ≤ min v (u + (l+c)) ∧
    min v (u + (l+c)) ≤ min v (u + l) + c := by
  rw [← add_assoc, ← min_add_add_right]
  exact ⟨min_le_min le_rfl (by linarith),min_le_min (by linarith) le_rfl⟩

theorem expand_cert (hb : 0 < b) {w : Vec (Row b E)} (hw : ∀ a, 0 ≤ w a)
    {d : ℝ} (h : G.Cert (compress w) d) : (G.expand b).Cert w d := by
  obtain ⟨walk,p,eq,hp⟩ := h
  let P : G.V ⊕ (E × Fin b) → ℝ := Sum.elim p
    (fun z => min (p (G.v z.1)) (p (G.u z.1) + pref w z.1 z.2.val))
  have stat (e : E) (i : ℕ) (hi : i ≤ b) :
      P (G.station b e i) = min (p (G.v e)) (p (G.u e) + pref w e i) := by
    by_cases hz : i = 0
    · simp [station,hz,P,pref,min_eq_right (hp e).1]
    by_cases lt : i < b
    · simp [station,hz,lt,P]
    · have he : i = b := by omega
      subst i
      simp [station,hz,P,pref_full,min_eq_left (hp e).2]
  refine ⟨G.lift_walk (H := G.expand b) Sum.inl (G.expand_edge hb w) walk,P,eq,?_⟩
  rintro ⟨e,i,j⟩
  change P (G.station b e i.val) ≤ P (G.station b e (i.val+1)) ∧
    P (G.station b e (i.val+1)) ≤ P (G.station b e i.val) + w (e,i,j)
  rw [stat _ _ i.isLt.le,stat _ _ i.isLt,pref_step]
  have z := band (u := p (G.u e)) (v := p (G.v e)) (l := pref w e i)
    (le_min (hw (e,i,false)) (hw (e,i,true)))
  refine ⟨z.1,z.2.trans (add_le_add_right ?_ _)⟩
  cases j
  · exact min_le_left _ _
  · exact min_le_right _ _

def double : Net (E × Bool) where
  V := G.V ⊕ E
  fv := inferInstance
  s := .inl G.s
  t := .inl G.t
  u z := if z.2 then .inr z.1 else .inl (G.u z.1)
  v z := if z.2 then .inl (G.v z.1) else .inr z.1

theorem double_simple (hg : G.Bare) : G.double.Simple := by
  refine ⟨⟨fun h => hg.1 (Sum.inl.inj h),?_⟩,?_⟩
  · rintro ⟨e,j⟩
    cases j <;> simp [double]
  · rintro ⟨e,i⟩ ⟨f,j⟩
    cases i <;> cases j <;> simp [double] <;> grind [Bare]

theorem double_cert {w : Vec (E × Bool)} (hw : ∀ a, 0 ≤ w a)
    {d : ℝ} (h : G.Cert (fun e => w (e,false) + w (e,true)) d) : G.double.Cert w d := by
  obtain ⟨walk,p,eq,hp⟩ := h
  let P : G.V ⊕ E → ℝ := Sum.elim p (fun e => min (p (G.v e)) (p (G.u e) + w (e,false)))
  refine ⟨G.lift_walk (H := G.double) Sum.inl ?_ walk,P,eq,?_⟩
  · exact fun e => .cat (.edge (e,false)) (.edge (e,true))
  · rintro ⟨e,j⟩
    obtain ⟨he,hc⟩ := hp e
    have hf := hw (e,false)
    have ht := hw (e,true)
    cases j
    · exact ⟨le_min he (le_add_of_nonneg_right hf),min_le_right _ _⟩
    · refine ⟨min_le_left _ _,?_⟩
      change p (G.v e) ≤ min (p (G.v e)) (p (G.u e) + w (e,false)) + w (e,true)
      rw [← min_add_add_right]
      exact le_min (by linarith) (by linarith)

def two : Net Bool where
  V := Bool
  fv := inferInstance
  s := false
  t := true
  u _ := false
  v _ := true

theorem two_cert (w : Vec Bool) (hw : ∀ i, 0 ≤ w i) : two.Cert w (base w) := by
  refine ⟨?_,fun i : Bool => if i then base w else 0, by simp [two],?_⟩
  · unfold base
    rcases le_total (w false) (w true) with he|he
    · rw [min_eq_left he]
      exact .edge false
    · rw [min_eq_right he]
      exact .edge true
  · intro e
    simp only [two,Bool.false_eq_true,↓reduceIte,zero_add]
    refine ⟨le_min (hw _) (hw _),?_⟩
    cases e
    · exact min_le_left _ _
    · exact min_le_right _ _

theorem exists_net (hb : 0 < b) (r : ℕ) :
    ∃ G : Net (Vars b r), G.Bare ∧ Fintype.card G.V ≤ Fintype.card (Vars b r) ∧
      ∀ w, (∀ e, 0 ≤ w e) → G.Cert w (dist b r w) := by
  induction r with
  | zero =>
    exact ⟨two, ⟨Bool.false_ne_true,fun _ => Bool.false_ne_true⟩,le_rfl,two_cert⟩
  | succ r ih =>
    obtain ⟨G,hg,n,ok⟩ := ih
    refine ⟨G.expand b,G.expand_bare hg,?_,?_⟩
    · change Fintype.card (G.V ⊕ Vars b r × Fin b) ≤ Fintype.card (Vars b r × Fin b × Bool)
      rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
        Fintype.card_fin,Fintype.card_bool]
      have h := Nat.mul_le_mul_left (Fintype.card (Vars b r)) hb
      nlinarith
    · intro w hw
      apply G.expand_cert hb hw
      apply ok
      exact fun _ => Finset.sum_nonneg fun _ _ => le_min (hw _) (hw _)

end Net
#print axioms Net.cert_exact
#print axioms Net.expand_cert
#print axioms Net.double_simple
#print axioms Net.double_cert
#print axioms Net.exists_net
end Batches
