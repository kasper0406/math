import SmithWideProduct

/-! Any nonzero central covector survives restriction of every
other bond to its heavy index except for the chosen leaf. -/
namespace SmithMixed.Flag.Joint.Wide
open Price Matrix Finset Bridge Branch Biased
open scoped Kronecker
noncomputable section

variable {K L F J I : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype F]
    {B : L → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
    {s : Chart F B} {d : J → F → K} {q : ∀ l, Law (B l)}
    {p : L → Law Bit} {c : I → (L → Bit) → K} {o j : L}

theorem tail (ht : Star p o) (hj : o ≠ j) :
    (p o).w 0 = (p j).w 0 + ∑ i ∈ rest o j, (p i).w 0 := by
  rw [show (p o).w 0 = _ from ht, ← add_sum_erase _ (fun l => (p l).w 0)
    (mem_erase.mpr ⟨hj.symm,mem_univ j⟩)]
  rfl

theorem row_hit (h : Balanced (grid (fun _ : L => Bit)) c p)
    (ht : Star p o) (ho : (p o).w 0 ≤ (p o).w 1)
    (hj : o ≠ j) (hp : 0 < (p j).w 0)
    (G : L → Mat K) (hg : ∀ l, Adapted (p l) (G l)) (u : Bit) :
    ∃ (i : I) (e : L → Bit), act (grid _) (c i) G e ≠ 0 ∧ e o = u ∧
      ∀ k ∈ rest o j, e k = 1 := by
  let f (k : L) (v : Bit) : ℝ :=
    if k=o then 1-mark u v else if k=j then 0 else mark 0 v
  have ha (l i) : 0 ≤ f l i := by unfold f mark; split_ifs <;> norm_num
  by_contra! hz
  have hh := (h G hg).test f 1 (by
    intro e he
    obtain ⟨i,hi⟩ := active.mp he
    have hu (k) := single_le_sum (f:=fun l => f l (e l)) (fun l _ => ha l _) (mem_univ k)
    by_cases h0 : e o = u
    · obtain ⟨k,hk,hne⟩ := hz i e hi h0
      have hk0 : e k = 0 := by unfold Bit at *; omega
      obtain ⟨hk1,hk2⟩ := mem_erase.mp hk
      simpa [f,(mem_erase.mp hk2).1,hk1,hk0,mark] using hu k
    simpa [f,mark,h0] using hu o)
  have he (k) (hk : k ∈ rest o j) : (p k).mean (f k) = (p k).w 0 := by
    obtain ⟨hk1,hk2⟩ := mem_erase.mp hk
    simp [f,(mem_erase.mp hk2).1,hk1,mark,Law.mean]
  have h1 : (p j).mean (f j) = 0 := by simp [f,hj.symm,Law.mean]
  have h2 : (p o).mean (f o) = 1 - (p o).w u := by
    fin_cases u <;> simp [f,Law.mean,mark,Fin.sum_univ_two] <;> linarith only [bit_total (p o)]
  have h3 : (p o).w 0 ≤ (p o).w u := by fin_cases u; exact le_rfl; exact ho
  rw [sum_rest hj,h1,h2,sum_congr rfl he] at hh
  linarith only [hh,h3,tail ht hj,hp]

theorem record (hj : o ≠ j) (G : L → Mat K) (hg : ∀ k ∈ rest o j, G k = 1)
    {e : L → Bit} (he : ∀ k ∈ rest o j, e k = 1) (i : I) :
    value (panel o j c i) (G o) (G j) (e o) (e j) = act (grid _) (c i) G e := by
  rw [← entry_cut hj _ _ _ _ hg]
  have hh : cut o j (grid (fun _ : L => Bit)) (c i) (fun _ => 1) =
      cut o j (grid _) (c i) e := by
    funext x
    have hu : Hit o j (grid (fun _ : L => Bit)) (fun _ => 1) x ↔ Hit o j (grid _) e x :=
      ⟨fun h k hk => (h k hk).trans (he k hk).symm,fun h k hk => (h k hk).trans (he k hk)⟩
    unfold cut; split_ifs <;> first | rfl | tauto
  unfold panel
  rw [hh]

theorem row (h : Balanced (grid (fun _ : L => Bit)) c p)
    (ht : Star p o) (ho : (p o).w 0 ≤ (p o).w 1)
    (hj : o ≠ j) (hp : 0 < (p j).w 0) (v : Bit → K) (hv : v ≠ 0) :
    ∃ (i : I) (b : Bit), v 0 * panel o j c i 0 b + v 1 * panel o j c i 1 b ≠ 0 := by
  have hex : ∃ U : Mat K, Adapted (p o) U ∧ ∃ u : Bit, ∀ b, U u b = v b := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by intro h1; apply hv; ext i; fin_cases i <;> simp [h0,h1]
      refine ⟨!![1,0;0,v 1],⟨by simp [det_fin_two,h1],?_⟩,1,?_⟩
      · intro a b he
        fin_cases a <;> fin_cases b <;> first | exact le_rfl | simp at he
      intro b; fin_cases b <;> simp [h0]
    refine ⟨!![v 0,v 1;0,1],⟨by simp [det_fin_two,h0],?_⟩,0,fun b => by fin_cases b <;> rfl⟩
    intro a b he
    fin_cases a <;> fin_cases b <;> first | exact le_rfl | exact ho | simp at he
  obtain ⟨U,hu,u,hv'⟩ := hex
  let G (k : L) := if k=o then U else 1
  obtain ⟨i,e,hi,he,hf⟩ := row_hit h ht ho hj hp G (Skew.change o U hu) u
  have hg (k) (hk : k ∈ rest o j) : G k = 1 := by simp [G,(mem_erase.mp (mem_erase.mp hk).2).1]
  rw [← record hj G hg hf,he,show G o = U by simp [G],show G j = 1 by simp [G,hj.symm]] at hi
  refine ⟨i,e j,?_⟩
  simpa [value,Matrix.one_apply,hv',Fin.sum_univ_two] using hi

#print axioms row
end
end SmithMixed.Flag.Joint.Wide
