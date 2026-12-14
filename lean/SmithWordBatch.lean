import SmithWordLeading

/-! Extract complete diagonal blocks from repeated short columns.
Only permutations inside the repeated columns need to be available.
All remaining slots are left fixed. -/
namespace SmithMixed.Flag.Joint.BlockWord
open Price Finset
noncomputable section

variable {D C Y : Type} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
    [Fintype D] [DecidableEq D] {n k d : ℕ} {G : Subgroup (Slots n)} {x : Word n D}
    {v : Y → D} {col : Y → C} {q : Law D}

/-- One batch labels slots by letters and partitions them into columns
that are initial segments of the same order. Its content equals the law. -/
structure Pattern (q : Law D) (v : Y → D) (col : Y → C) (d : ℕ) where
  rank : D → ℕ
  inj : Function.Injective rank
  bound : ∀ i, rank i < d
  init : Initial v (fun i => (rank i : ℝ)) col
  freq : ∀ i, (Fintype.card Y : ℝ) * q.w i = ((profile v i).val : ℝ)
  pos : 0 < Fintype.card Y

/-- Only the displayed transpositions are required of the subgroup.
The other slots and any additional elements are unrestricted. -/
def HasBatches (v : Y → D) (col : Y → C) (x : Word n D) (G : Subgroup (Slots n)) (k : ℕ) :=
  ∃ e : Fin k × Y ↪ Fin n, (∀ i a, x (e (i,a)) = v a) ∧
    ∀ i a b, col a = col b → Equiv.swap (e (i,a)) (e (i,b)) ∈ G

omit [Fintype C] [DecidableEq C] [DecidableEq Y] [DecidableEq D] in
theorem HasBatches.weight (h : HasBatches v col x G k)
    (q : Law D) {c : ℝ} (hc : 0 ≤ c) (hle : c ≤ 1) (hp : ∀ i, c ≤ q.w i)
    {B : ℕ} (hn : n ≤ k * Fintype.card Y + B) :
    c^B * (mass q v)^k ≤ (words n q).w x := by
  obtain ⟨e,he,_⟩ := h
  let s := univ.image e
  have hs : s.card = k * Fintype.card Y := by
    rw [show s = _ from rfl,card_image_of_injective _ e.injective,card_univ,
      Fintype.card_prod,Fintype.card_fin]
  have hw : ∏ i ∈ s, q.w (x i) = (mass q v)^k := by
    rw [show s = _ from rfl,prod_image e.injective.injOn,Fintype.prod_prod_type]
    simp only [he,prod_const,card_univ,Fintype.card_fin,mass]
  have hb : (univ \ s).card ≤ B := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hs]
    omega
  change _ ≤ ∏ i, q.w (x i)
  rw [← prod_sdiff (subset_univ s),hw]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (prod_nonneg fun _ _ => q.nn _) _)
  refine (pow_le_pow_of_le_one hc hle hb).trans ?_
  rw [← prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hc) (fun i _ => hp (x i))

def skew (P : Pattern q v col d) (k : ℕ) : Fin k × Y ↪ Fin (k+d) × Y where
  toFun a := (⟨a.1.val + P.rank (v a.2),Nat.add_lt_add a.1.isLt (P.bound _)⟩,a.2)
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    obtain ⟨h,rfl⟩ := Prod.mk.inj h
    exact Prod.ext (Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))) rfl

theorem Pattern.leading (P : Pattern q v col d) (h : HasBatches v col x G (k+d)) :
    ∃ τ : Fin ((Fintype.card (Anagrams v))^k) → Slots n, LeadingWords G x τ := by
  obtain ⟨e,he,hg⟩ := h
  let u := fun a : Fin (k+d) × Y => v a.2
  let b := fun a : Fin (k+d) × Y => (a.1,col a.2)
  let f := fun i => (P.rank i : ℝ)
  have hi : Initial u f b := by
    constructor
    · intro a a' hc hv
      obtain ⟨h1,h2⟩ := Prod.mk.inj hc
      exact Prod.ext h1 (P.init.1 _ _ h2 hv)
    · intro a i hh
      obtain ⟨j,hj,hj'⟩ := P.init.2 a.2 i hh
      exact ⟨(a.1,j),Prod.ext rfl hj,hj'⟩
  refine hi.blocks (fun _ _ he => P.inj (Nat.cast_injective he))
    (fun c => (c.1.val : ℝ)) (fun _ => Nat.cast_nonneg _) e (fun a => he _ _) ?_
    v (skew P k) (fun _ _ => rfl) ?_
  · rintro ⟨i,a⟩ ⟨j,b'⟩ h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    change i = j at h1
    subst j
    exact hg i a b' h2
  · intro i j
    change ((i.val + P.rank (v j) : ℕ) : ℝ) - (P.rank (v j) : ℝ) = _
    simp


variable {h : ℕ}

def Pattern.scaled (P : Pattern q v col d) (hp : 0 < h) :
    Pattern q (fun a : Fin h × Y => v a.2) (fun a => (a.1,col a.2)) d where
  rank := P.rank
  inj := P.inj
  bound := P.bound
  init := by
    constructor
    · intro a a' hc hv
      obtain ⟨h1,h2⟩ := Prod.mk.inj hc
      exact Prod.ext h1 (P.init.1 _ _ h2 hv)
    · intro a i hh
      obtain ⟨j,hj,hj'⟩ := P.init.2 a.2 i hh
      exact ⟨(a.1,j),Prod.ext rfl hj,hj'⟩
  freq i := by
    let e : Fiber (fun a : Fin h × Y => v a.2) i ≃ Fin h × Fiber v i :=
      ⟨fun a => (a.val.1,⟨a.val.2,a.property⟩),
        fun y => ⟨(y.1,y.2.val),y.2.property⟩,fun _ => rfl,fun _ => rfl⟩
    conv_lhs => rw [Fintype.card_prod,Nat.cast_mul,mul_assoc,P.freq]
    simp only [profile,Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul]
  pos := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_pos hp P.pos

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y] in
theorem HasBatches.group {u : ℕ} (H : HasBatches v col x G u) (hh : k*h ≤ u) :
    HasBatches (fun a : Fin h × Y => v a.2) (fun a => (a.1,col a.2)) x G k := by
  obtain ⟨e,he,hg⟩ := H
  let f : Fin k × Fin h ↪ Fin u := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hh)
  let a : Fin k × (Fin h × Y) ↪ Fin u × Y :=
    ⟨fun b => (f (b.1,b.2.1),b.2.2),fun b c hbc => by
      obtain ⟨h1,h2⟩ := Prod.mk.inj hbc
      obtain ⟨h3,h4⟩ := Prod.mk.inj (f.injective h1)
      exact Prod.ext h3 (Prod.ext h4 h2)⟩
  refine ⟨a.trans e,fun i j => he (f (i,j.1)) j.2,?_⟩
  rintro i ⟨j,b⟩ ⟨k,c⟩ h
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  change j = k at h1
  subst k
  exact hg (f (i,j)) b c h2

theorem Pattern.weighed (P : Pattern q v col d) (H : HasBatches v col x G (k+d))
    {c r s : ℝ} (hc : 0 ≤ c) (hle : c ≤ 1) (hp : ∀ i, c ≤ q.w i)
    (hs : 0 < s) (hs' : s ≤ 1) (hprob : s^(Fintype.card Y) ≤ prob q v)
    {B : ℕ} (hn : n ≤ k*Fintype.card Y + B) (hr : (r/s)^n ≤ c^B) :
    ∃ (m : ℕ) (τ : Fin m → Slots n), LeadingWords G x τ ∧
        r^n ≤ (m : ℝ) * (words n q).w x := by
  have hh : HasBatches v col x G k := by
    obtain ⟨e,he,hg⟩ := H
    let f := (Fin.castLEEmb (Nat.le_add_right k d)).prodMap (Function.Embedding.refl Y)
    exact ⟨f.trans e,fun i j => he _ _,fun i a b hab => hg _ _ _ hab⟩
  have hkn : k * Fintype.card Y ≤ n := by
    obtain ⟨e,_⟩ := hh
    simpa [Fintype.card_prod] using Fintype.card_le_of_embedding e
  obtain ⟨τ,hτ⟩ := P.leading H
  refine ⟨_,τ,hτ,?_⟩
  rw [div_pow] at hr
  rw [Nat.cast_pow]
  calc
    r^n ≤ c^B * s^n := (div_le_iff₀ (pow_pos hs _)).mp hr
    _ ≤ c^B * (s^(Fintype.card Y))^k := by
      rw [← pow_mul,mul_comm (Fintype.card Y)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le hs' hkn) (by positivity)
    _ ≤ c^B * (prob q v)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hprob k) (by positivity)
    _ = (Fintype.card (Anagrams v) : ℝ)^k * (c^B * (mass q v)^k) := by
      rw [prob,mul_pow,mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hh.weight q hc hle hp hn) (by positivity)

#print axioms Pattern.leading
#print axioms Pattern.scaled
#print axioms HasBatches.group
#print axioms Pattern.weighed
end
end SmithMixed.Flag.Joint.BlockWord
