import SmithOverlapOffset

/-! A spectator leg, on which at least one of the inputs is scalar,
has exactly separable basis changes and test scores. -/
namespace SmithMixed.Flag.Bridge.Overlap
open Price Finset Matrix
noncomputable section

variable {K A B : Type} [Field K] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {p : Law A} {q : Law B} {M : Matrix (A × B) (A × B) K} {z : A × B → ℝ}

structure Apart (p : Law A) (q : Law B) (M : Matrix (A × B) (A × B) K) (z : A × B → ℝ)
    (U : Matrix A A K) (V : Matrix B B K) (u : A → ℝ) (v : B → ℝ) : Prop where
  left : Adapted p U
  right : Adapted q V
  entries : ∀ a b x y, M (a,b) (x,y) = U a x * V b y
  scores : ∀ a b, z (a,b) = u a + v b

omit [DecidableEq A] [DecidableEq B] in
theorem mean_add (p : Law A) (q : Law B) (u : A → ℝ) (v : B → ℝ)
    (hz : ∀ a b, z (a,b) = u a + v b) :
    (p.prod q).mean z = p.mean u + q.mean v := by
  rw [Law.prod_mean]
  simp only [hz,Law.mean_add,Law.mean_const]

theorem apart (hm : Adapted (p.prod q) M) (z : A × B → ℝ)
    (hs : Subsingleton A ∨ Subsingleton B) : ∃ U V u v, Apart p q M z U V u v := by
  rcases hs with ha | hb
  · obtain ⟨x,_,_⟩ := exists_ne_zero_of_sum_ne_zero (p.total.trans_ne one_ne_zero)
    refine ⟨1,_,fun _ => 0,fun b => z (x,b),⟨⟨by simp,fun a b _ => (ha.elim a b) ▸ le_rfl⟩,
      point_adapted x ha hm,?_,?_⟩⟩
    · intro a b i j
      rw [ha.elim a x,ha.elim i x,Matrix.one_apply_eq,one_mul]; rfl
    intro a b
    rw [ha.elim a x,zero_add]
  obtain ⟨y,_,_⟩ := exists_ne_zero_of_sum_ne_zero (q.total.trans_ne one_ne_zero)
  refine ⟨_,1,fun a => z (a,y),fun _ => 0,⟨point_adapted y hb (swap_adapted hm),
    ⟨by simp,fun a b _ => (hb.elim a b) ▸ le_rfl⟩,?_,?_⟩⟩
  · intro a b i j
    rw [hb.elim b y,hb.elim j y,Matrix.one_apply_eq,mul_one]; rfl
  intro a b
  rw [hb.elim b y,add_zero]

theorem apart_if (hm : Adapted (p.prod q) M) (z : A × B → ℝ)
    (P : Prop) (hs : P → Subsingleton A ∨ Subsingleton B) :
    ∃ U V u v, P → Apart p q M z U V u v := by
  by_cases h : P
  · obtain ⟨U,V,u,v,hh⟩ := apart hm z (hs h)
    exact ⟨U,V,u,v,fun _ => hh⟩
  exact ⟨0,0,0,0,fun hp => (h hp).elim⟩

#print axioms apart_if
end
end SmithMixed.Flag.Bridge.Overlap
