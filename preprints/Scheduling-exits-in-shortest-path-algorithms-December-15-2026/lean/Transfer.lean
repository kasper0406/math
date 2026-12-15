import Trace
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
namespace OrderedBuckets.Split
open Finset
open scoped Classical
noncomputable section

variable {r h b : ℕ}

abbrev Instance (r h : ℕ) := Fin r → Fin (2^h)

structure Schedule (r h : ℕ) where
  group : Fin r → ℕ
  left : Fin (2^h) → ℕ
  right : Fin (2^h) → ℕ
  split : ∀ i, i.val+1 < 2^h → left i < right i

def Follows (s : Schedule r h) (p : Instance r h) (x : Fin r) :=
  ∀ i, i.val+1 < 2^h →
    (p x ≤ i → s.group x ≤ s.left i) ∧ (i < p x → s.right i ≤ s.group x)

def bad (s : Schedule r h) (p : Instance r h) :=
  univ.filter (fun x => ¬ Follows s p x)

theorem agree {s : Schedule r h} {p q : Instance r h} {x : Fin r}
    (a : Follows s p x) (c : Follows s q x) : p x = q x := by
  rcases lt_trichotomy (p x) (q x) with l|e|l
  · have u : (p x).val+1 < 2^h := by omega
    exact ((s.split _ u).not_ge (((c _ u).2 l).trans ((a _ u).1 le_rfl))).elim
  · exact e
  · have u : (q x).val+1 < 2^h := by omega
    exact ((s.split _ u).not_ge (((a _ u).2 l).trans ((c _ u).1 le_rfl))).elim

theorem plain {s : Schedule r h} {A : Finset (Instance r h)}
    (ok : ∀ p ∈ A, ∀ x, Follows s p x) : A.card ≤ 1 := by
  rw [card_le_one]
  intro p hp q hq
  exact funext fun x => agree (ok p hp x) (ok q hq x)

theorem capacity {s : Schedule r h} {A : Finset (Instance r h)}
    (ok : ∀ p ∈ A, (bad s p).card ≤ b) : A.card ≤ 2^(r+h*b) := by
  have embeddings (u : Finset (Fin r)) (hu : u.card ≤ b) :
      Nonempty (u ↪ Fin b) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hu)
  let emb (u : Finset (Fin r)) (hu : u.card ≤ b) := Classical.choice (embeddings u hu)
  let code (p : A) : Finset (Fin r) × (Fin b → Fin (2^h)) :=
    let t := bad s p.val
    (t, Function.extend (emb t (ok _ p.property)) (fun x => p.val x.val)
       (fun _ => ⟨0,by positivity⟩))
  have inj : Function.Injective code := by
    intro p q eq
    have same : bad s p.val = bad s q.val := congrArg Prod.fst eq
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ bad s p.val
    · have recover (z : A) (u : Finset (Fin r)) (hu : u.card ≤ b) (e : u = bad s z.val)
          (m : x ∈ u) : (code z).2 (emb u hu ⟨x,m⟩) = z.val x := by
        subst u
        exact (emb _ hu).injective.extend_apply (fun i => z.val i.val)
          (fun _ => (⟨0,by positivity⟩ : Fin (2^h))) ⟨x,m⟩
      rw [← recover p _ (ok _ p.property) rfl hx,
          ← recover q _ (ok _ p.property) same hx,eq]
    · have hq : x ∉ bad s q.val := same ▸ hx
      simp only [bad,mem_filter,mem_univ,true_and,not_not] at hx hq
      exact agree hx hq
  have cap := Fintype.card_le_of_injective code inj
  simpa [Fintype.card_prod,Fintype.card_fun,Fintype.card_finset,pow_add,pow_mul] using cap

inductive Tree (r h b : ℕ) : ℕ → ℕ → Prop
  | leaf (s : Schedule r h) (A : Finset (Instance r h)) (ok : ∀ p ∈ A, (bad s p).card ≤ b) :
      Tree r h b A.card 0
  | node {x y z a c d} : Tree r h b x a → Tree r h b y c → Tree r h b z d →
      Tree r h b (x+y+z) (a+c+d+(x+y+z))

theorem lower_bound {N c : ℕ} (tree : Tree r h b N c) :
    (N:ℝ)*Real.log N ≤ (c:ℝ)*Real.log 3 + (N:ℝ)*(r+h*b : ℕ)*Real.log 2 := by
  have convertTree {n d : ℕ} (p : Tree r h b n d) : Runs (r+h*b) n d 0 := by
    induction p with
    | leaf s A ok =>
      simpa using (Runs.leaf (r:=r+h*b) A.card 0 (by simpa using capacity ok))
    | node _ _ _ a c d => exact .branch a c d
  simpa using accounting (convertTree tree)

#print axioms agree
#print axioms plain
#print axioms capacity
#print axioms lower_bound
end
end OrderedBuckets.Split
