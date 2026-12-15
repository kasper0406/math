import QueueWorst

/-! Drop the returns to the source and allow both orientations. The paper
  reduces a physical FIFO / top-K execution to a normalized script by
  completing the last K rows separately. Here we check the metric, the
  available allowance, and the bound on such normalized scripts. -/
namespace QueueChain
open Finset
open scoped Classical
variable {r h : ℕ} {π : Family r h}

def Link (π : Family r h) (u v : Node r h) (w : ℕ) :=
  (Arc π u v w ∧ v ≠ none) ∨ (Arc π v u w ∧ u ≠ none)

inductive UWalk (π : Family r h) : Node r h → ℕ → Prop
  | root : UWalk π none 0
  | step {u v d w} : UWalk π u d → Link π u v w → UWalk π v (d+w)

theorem rising {u v : Node r h} {w : ℕ} (a : Arc π u v w) (ne : v ≠ none) :
    metric π u < metric π v := by
  cases a with
  | back => contradiction
  | beginAt => simp [metric,relay,depth]
  | chain i j k eq => simp [metric,relay,depth]; omega
  | issue i j =>
    have := large π i j.val
    simp [metric,relay,cell,depth]
    omega
  | send i j k eq =>
    have := rises π i (j := j.val) (l := k.val) (by omega) (by omega)
    simp [metric,cell]; omega

theorem link_bound {u v : Node r h} {w : ℕ} (e : Link π u v w) :
    0 < w ∧ metric π v ≤ metric π u + w := by
  rcases e with ⟨a,_⟩|⟨a,ne⟩
  · exact arc_bound a
  · exact ⟨(arc_bound a).1,(rising a ne).le.trans (Nat.le_add_right _ _)⟩

theorem keep_exact {u : Node r h} {d : ℕ} (p : Walk π u d) (eq : d = metric π u) :
    UWalk π u d := by
  induction p with
  | root => exact .root
  | @step u v d w p a ih =>
    have bound := (exact_metric π u).2 _ p
    have := arc_bound a
    have ne : v ≠ none := by rintro rfl; simp [metric] at eq; omega
    exact .step (ih (by omega)) (Or.inl ⟨a,ne⟩)

theorem undirected_metric (π : Family r h) (u : Node r h) :
    UWalk π u (metric π u) ∧ ∀ d, UWalk π u d → metric π u ≤ d := by
  refine ⟨keep_exact (exact_metric π u).1 rfl,?_⟩
  intro d walk
  induction walk with
  | root => exact le_rfl
  | step _ e ih => exact (link_bound e).2.trans (Nat.add_le_add_right ih _)

theorem reserve (h t : ℕ) (hh : 0 < h) :
    budget h t / 2 + 2*h*(h+1)*quota t ≤ budget h t := by
  have sm : 256 * quota t ≤ base h t := by
    apply Nat.mul_le_mul_right
    exact (show 256 = (2:ℕ)^8 by decide).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have b : 32 * (2*(2*h*(h+1)*quota t)) ≤ base h t * h * h := by
    nlinarith only [Nat.mul_le_mul_right (h*h) sm,
      Nat.mul_le_mul_right (h*quota t) hh]
  unfold budget
  omega

def short {h t : ℕ} (π : Inputs h t) (tree : Tree (rows h t)) :=
  ∃ xs ∈ traces (budget h t / 2) tree,
    timely π (quota t) (budget h t / 2 + 2*h*(h+1)*quota t) xs

theorem traces_mono {r a b : ℕ} (le : a ≤ b) (tree : Tree r) :
    traces a tree ⊆ traces b tree := by
  induction tree generalizing a b with
  | leaf => simp [traces]
  | ask x y z ihx ihy ihz =>
    cases a with
    | zero => simp [traces]
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        have p : a ≤ b := by omega
        simp only [traces]
        exact union_subset_union (union_subset_union (ihx p) (ihy p)) (ihz p)

theorem both_bounds (h t : ℕ) (hh : 0 < h) (n : ℕ) (alg : Fin n → Tree (rows h t)) :
    ∃ π : Inputs h t,
      (∀ u v w, Link π u v w → 0 < w) ∧
      (∀ v, UWalk π v (metric π v) ∧ ∀ d, UWalk π v d → metric π v ≤ d) ∧
      (∀ v, Walk π v (metric π v) ∧ ∀ d, Walk π v d → metric π v ≤ d) ∧
      4 * (univ.filter (fun i => easy (h := h) (t := t) π (alg i) ∨
        short (h := h) (t := t) π (alg i))).card ≤ n := by
  obtain ⟨π,_,metric_ok,small⟩ := queue_bound h t hh n alg
  refine ⟨π,fun _ _ _ a => (link_bound a).1, undirected_metric π,metric_ok,?_⟩
  apply le_trans _ small
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases (mem_filter.mp hi).2 with e|⟨xs,hx,ok⟩
  · exact e
  · exact ⟨xs,traces_mono (Nat.div_le_self _ _) _ hx,ok.1,ok.2.trans (reserve h t hh)⟩

#print axioms link_bound
#print axioms keep_exact
#print axioms undirected_metric
#print axioms reserve
#print axioms both_bounds
end QueueChain
