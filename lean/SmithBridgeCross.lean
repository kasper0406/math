import SmithBridgeSide

/-! Composition through the common C×B grid. No uniformity, genericity,
or nonsingularity of a member of either matrix space is assumed. -/
namespace SmithMixed.Flag.Bridge
open Price Finset Matrix
noncomputable section

variable {K A B C D I J : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype I] [Fintype J]

def cross (X : A → B → K) (Y : D → C → K)
    (M : Matrix (C × A) (C × A) K) (N : Matrix (B × D) (B × D) K)
    (i : C × A) (j : B × D) :=
  ∑ k : C × B, part X M i k * part Y N j k.swap

theorem cross_mul (X : A → B → K) (Y : D → C → K)
    (M U : Matrix (C × A) (C × A) K) (N V : Matrix (B × D) (B × D) K)
    (i : C × A) (j : B × D) :
    cross X Y (U*M) (V*N) i j =
      ∑ a, ∑ b, U i a * V j b * cross X Y M N a b := by
  have hm (k : C × B) : part X (U*M) i k = ∑ a, U i a * part X M a k := by
    simp only [part,Matrix.mul_apply,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  have hn (k : B × C) : part Y (V*N) j k = ∑ a, V j a * part Y N a k := by
    simp only [part,Matrix.mul_apply,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  simp only [cross,hm,hn,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun k _ => by ring

variable {X : I → A → B → K} {Y : J → D → C → K}
    {M : Matrix (C × A) (C × A) K} {N : Matrix (B × D) (B × D) K}

theorem orthogonal {P : C × A → Prop} {Q : B × D → Prop}
    (h : ∀ i j, P i → Q j → ∀ x y, cross (X x) (Y y) M N i j = 0)
    (c : C) (b : B) (w : I × A → K) (v : J × D → K) :
    ∑ k : C × B, combine (pieces X M P c) w k * combine (pieces Y N Q b) v k.swap = 0 := by
  classical
  simp only [combine,sum_mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun x _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun y _ => ?_
  by_cases hp : P (c,x.2)
  · by_cases hq : Q (b,y.2)
    · have he := h (c,x.2) (b,y.2) hp hq x.1 y.1
      refine Eq.trans ?_ (show w x * v y * cross (X x.1) (Y y.1) M N (c,x.2) (b,y.2) = 0
        by rw [he,mul_zero])
      rw [cross,mul_sum]
      exact sum_congr rfl fun k _ => by simp only [pieces,hp,hq,ite_true]; ring
    simp [pieces,hq]
  simp [pieces,hp]

variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    {p : Law A} {q : Law B} {r : Law C} {s : Law D}

theorem ordered (hx : Stable X p q) (hy : Stable Y s r)
    {f : C → ℕ} {g : B → ℕ} (hi : Function.Injective f) (hj : Function.Injective g)
    (ho : ∀ i j, r.w i < r.w j → f i < f j) (ho' : ∀ i j, q.w i < q.w j → g i < g j)
    (hd : M.det ≠ 0) (hm : ∀ i j, M i j ≠ 0 → key f p i ≤ key f p j)
    (hd' : N.det ≠ 0) (hn : ∀ i j, N i j ≠ 0 → key g s i ≤ key g s j)
    (u : C × A → ℝ) (v : B × D → ℝ) (a : ℝ)
    (ha : ∀ x y i j, cross (X x) (Y y) M N i j ≠ 0 → a ≤ u i + v j) :
    a ≤ (r.prod p).mean u + (q.prod s).mean v := by
  apply of_cuts (r.prod p) (q.prod s)
    (R := fun i j => ∃ x y, cross (X x) (Y y) M N i j ≠ 0) _ (fun i j ⟨x,y,h⟩ => ha x y i j h)
  intro P Q hh
  have h (i j) (hp : P i) (hq : Q j) (x y) : cross (X x) (Y y) M N i j = 0 :=
    by_contra fun he => hh i j hp hq ⟨x,y,he⟩
  obtain ⟨S,F,hP,hF,hc,hw⟩ := expand hx hi ho hd hm P
  obtain ⟨T,G,hQ,hG,hb,hv⟩ := expand hy hj ho' hd' hn Q
  refine le_trans (add_le_add hP hQ) (grid_bound r q hF hG hc hb ?_)
  intro i j hS hT
  obtain ⟨w,he⟩ := hw i hS
  obtain ⟨z,he'⟩ := hv j hT
  rw [he,he']
  exact orthogonal h _ _ w z

theorem product (hx : Stable X p q) (hy : Stable Y s r)
    (hm : Adapted (r.prod p) M) (hn : Adapted (q.prod s) N)
    (u : C × A → ℝ) (v : B × D → ℝ) (a : ℝ)
    (ha : ∀ x y i j, cross (X x) (Y y) M N i j ≠ 0 → a ≤ u i + v j) :
    a ≤ (r.prod p).mean u + (q.prod s).mean v := by
  obtain ⟨f,hi,ho⟩ := refine_order r.w
  obtain ⟨g,hj,ho'⟩ := refine_order q.w
  obtain ⟨U,σ,hu,hu',hd,ht⟩ := arbitrary_split hm u (key f p)
  obtain ⟨V,τ,hv,hv',hd',ht'⟩ := arbitrary_split hn v (key g s)
  refine le_trans (ordered hx hy hi hj ho ho' hd ht hd' ht' _ _ a ?_) (add_le_add hu hv)
  intro x y i j he
  rw [cross_mul] at he
  obtain ⟨i',_,he'⟩ := exists_ne_zero_of_sum_ne_zero he
  obtain ⟨j',_,hh⟩ := exists_ne_zero_of_sum_ne_zero he'
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hh
  exact (ha x y i' j' hr).trans (add_le_add
    (hu' i i' (mul_ne_zero_iff.mp hl).1) (hv' j j' (mul_ne_zero_iff.mp hl).2))

#print axioms ordered
#print axioms product
end
end SmithMixed.Flag.Bridge
