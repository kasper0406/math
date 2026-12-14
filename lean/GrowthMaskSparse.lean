import GrowthMaskMetric

/-! The two budgets can count only attained labels, and the ambient
abelian group may be infinite. Includes ordinary polynomial encodings. -/
namespace GrowthMask
open Finset
noncomputable section

variable {H G P Q : Type} [Fintype H] [AddCommGroup G]
    {x y : H → H → G}

/-- One code for aligned sums, and one code per anchor for differences.
No global finite-group hypothesis is needed. -/
theorem Decodes.compressed [Fintype P] [Fintype Q] (hd : Decodes x y)
    (t : H → H → H → P) (b : H → H → H → H → Q)
    (ht : ∀ i j k l m o, t i j k = t l m o → x i j + y j k = x l m + y m o)
    (hb : ∀ h i j k l m o, b h i j k = b h l m o → x i j - y h k = x l m - y h o) :
    Fintype.card H ^ 5 ≤ Fintype.card Q * Fintype.card P := by
  apply Unique.order (t:=t) (b:=b)
  · intro h i j k l m o hp hq
    have hu := ht l m o l h o hp
    exact hd.separates.rigid h i j k l m o (congrArg (· + 0) hu) (hb h i j k l m o hq)
  · intro i j k l m o he
    have hh := hd i j o l j k m (ht i j k l m o he)
    exact ⟨hh.1,hh.2.2.symm⟩

theorem Decodes.sparse (hd : Decodes x y) (U V : Finset G)
    (hu : ∀ i j k, x i j + y j k ∈ U) (hv : ∀ h i j k, x i j - y h k ∈ V) :
    Fintype.card H ^ 5 ≤ V.card * U.card := by
  have hh := hd.compressed (P:=↥U) (Q:=↥V)
    (fun i j k => ⟨_,hu i j k⟩) (fun h i j k => ⟨_,hv h i j k⟩)
    (fun _ _ _ _ _ _ he => congrArg Subtype.val he)
    (fun _ _ _ _ _ _ _ he => congrArg Subtype.val he)
  simpa only [Fintype.card_coe] using hh

theorem Decodes.degree {x y : H → H → ℤ} (hd : Decodes x y) (u v : ℕ)
    (hx : ∀ i j, 0 ≤ x i j ∧ x i j ≤ u) (hy : ∀ j k, 0 ≤ y j k ∧ y j k ≤ v) :
    Fintype.card H ^ 5 ≤ (u+v+1)^2 := by
  have hu : ∀ i j k, x i j + y j k ∈ Icc (0:ℤ) (u+v) := by
    intro i j k
    rw [mem_Icc]
    exact ⟨add_nonneg (hx i j).1 (hy j k).1,add_le_add (hx i j).2 (hy j k).2⟩
  have hv : ∀ h i j k, x i j - y h k ∈ Icc (-(v:ℤ)) u := by
    intro h i j k
    rw [mem_Icc]
    have := hx i j
    have := hy h k
    omega
  have hh := hd.sparse _ _ hu hv
  rw [Int.card_Icc,Int.card_Icc] at hh
  have ha : ((u:ℤ)+1 - -v).toNat = u+v+1 := by omega
  have hb : ((u:ℤ)+v+1 - 0).toNat = u+v+1 := by omega
  rwa [ha,hb,← sq] at hh

omit [Fintype H] in
theorem decodes_of_linear {𝕜 : Type} [Field 𝕜] [DecidableEq H] (u v : H → H → 𝕜)
    (D : H → H → G → 𝕜)
    (h : ∀ i j k l m o, u i j * v m o * D l k (x i j + y m o) =
      if i=l ∧ j=m ∧ k=o then 1 else 0) : Decodes x y := by
  intro i j k l m o a he
  by_contra ht
  have hm (p q r) := h p q r p q r
  simp only [and_self,ite_true] at hm
  have hu : u i j ≠ 0 := by
    intro hz
    simpa [hz] using hm i j k
  have hv : v m o ≠ 0 := by
    intro hz
    simpa [hz] using hm i m o
  have hd : D l k (x l a + y a k) ≠ 0 := by
    intro hz
    simpa [hz] using hm l a k
  have hb := h i j k l m o
  rw [ite_eq_right ht,he] at hb
  exact mul_ne_zero (mul_ne_zero hu hv) hd hb

theorem polynomial {x y : H → H → ℤ} {𝕜 : Type} [Field 𝕜] [DecidableEq H]
    (u v : H → H → 𝕜) (D : H → H → ℤ → 𝕜)
    (h : ∀ i j k l m o, u i j * v m o * D l k (x i j + y m o) =
      if i=l ∧ j=m ∧ k=o then 1 else 0)
    (a b : ℕ) (hx : ∀ i j, 0 ≤ x i j ∧ x i j ≤ a)
    (hy : ∀ j k, 0 ≤ y j k ∧ y j k ≤ b) :
    Fintype.card H ^ 5 ≤ (a+b+1)^2 :=
  (decodes_of_linear u v D h).degree a b hx hy

#print axioms Decodes.compressed
#print axioms Decodes.sparse
#print axioms polynomial

open GrowthSeed Matrix
variable [Fintype G] {χ : G → G → ℂ} {w : G → ℂ}
    {X Y Z : G → Matrix H H ℂ} {a r e ε : ℝ} {z : H → H → G}

/-- A third additive label can be absorbed at the fixed output. Neither
the table nor its mask needs orthogonality or phase assumptions here. -/
theorem any_gap_order (hg : Gap χ w x y z r e) (hr : e < r) :
    Fintype.card H ^ 5 ≤ Fintype.card G ^ 2 := by
  apply Decodes.order (x:=x) (y:=y)
  intro i j k l m o h hh
  by_contra ht
  have ha := (hg i m k l j o).2 (fun p => ht ⟨p.1,p.2.1.symm,p.2.2⟩)
  have hb := (hg l h k l h k).1 ⟨rfl,rfl,rfl⟩
  rw [hh] at ha
  exact (not_le_of_gt hr) (hb.trans ha)

theorem robust_order [DecidableEq H] (hn : Near X Y Z χ w x y z ε)
    (hu : GrowthCircuit.Uniform a X Y Z) (hb : 2*ε < (Fintype.card G * a)⁻¹) :
    Fintype.card H ^ 5 ≤ Fintype.card G ^ 2 :=
  any_gap_order (hn.gap hu) (rescale (H:=H) hb hu.1).1

theorem exact_order [DecidableEq H] (hm : Labels X Y Z χ w)
    (hu : GrowthCircuit.Uniform a X Y Z) :
    Fintype.card H ^ 5 ≤ Fintype.card G ^ 2 := by
  have hn : Near X Y Z χ w hm.x hm.y hm.z 0 := by
    intro i j k l m o
    obtain ⟨d,hd,ht⟩ := hm.factors i j k l m o
    exact ⟨d,hd,by simp [ht]⟩
  have ha := hu.1
  exact robust_order hn hu (by rw [mul_zero]; positivity)

#print axioms any_gap_order
#print axioms robust_order
#print axioms exact_order
end
end GrowthMask
