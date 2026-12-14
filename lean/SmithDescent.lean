import SmithDescentRow

/-! Descent of passive-family uniform balance through a possibly infinite
Galois extension. Compare Barez, Section 9.1. The proof uses normalized
least-square witnesses, without an assumption about invariant polynomials. -/
namespace SmithMixed.Flag.Optimal
open Price Matrix Finset
noncomputable section

variable {L K E I : Type} [Fintype L] {A : L → Type} [∀ l, Fintype (A l)]
    [∀ l, DecidableEq (A l)] [Field K] [Fintype E]
    {t : I → Chart E A} {c : I → E → K} {p : ∀ l, Law (A l)}
    {b m : ℝ} {M : Moves K A} {z : Weights A}

theorem Least.normalized (h : Least t c p b m M z)
    (hu : ∀ l i j, (p l).w i = (p l).w j) :
    ∃ (N : Moves K A) (w : Weights A) (f : ∀ l, A l → ℕ), Least t c p b m N w ∧
      ∀ l, Function.Injective (f l) ∧ (N l).BlockTriangular (f l) ∧ Normal (w l) (N l) := by
  choose f hf _ using fun l => refine_order (fun _ : A l => (0:ℕ))
  choose R σ hs hr hd he using fun l => split (M := M l) (p := p l)
    ⟨h.1.1 l,fun i j _ => (hu l i j).le⟩ (z l) (f l)
    (fun i j hlt => ((hu l i j).not_lt hlt).elim)
  let w := fun l i => z l (σ l i)
  have ht (l : L) : (R l * M l).BlockTriangular (f l) :=
    fun i j hlt => by by_contra hn; exact hlt.not_ge (he l i j hn)
  choose S hd' hs' ht' hn using fun l => normalize (hf l) (ht l) (hd l) (w l)
  exact ⟨_,w,f,(h.transform R σ hs hr hd).transform S (fun _ => Equiv.refl _)
    (fun _ _ => rfl) hs' hd',fun l => ⟨hf l,ht' l,hn l⟩⟩

variable {F : Type} [Field F]

theorem map_act (φ : K →+* F) (t : Chart E A) (c : E → K) (N : Moves K A) (x : ∀ l, A l) :
    act t (fun e => φ (c e)) (fun l => φ.mapMatrix (N l)) x = φ (act t c N x) := by
  simp [act,map_sum,map_prod,map_mul,RingHom.mapMatrix_apply]

omit [Fintype L] in
theorem map_det_ne (φ : K →+* F) (M : Moves K A) (l : L) :
    (φ.mapMatrix (M l)).det ≠ 0 ↔ (M l).det ≠ 0 := by
  rw [← RingHom.map_det,map_ne_zero_iff _ φ.injective]

theorem unmap (φ : K →+* F)
    (h : Passive t (fun j e => φ (c j e)) p) : Passive t c p := by
  intro M hd z b hb
  refine h (fun l => φ.mapMatrix (M l)) (fun l => (map_det_ne φ M l).mpr (hd l)) z b ?_
  intro j x hx
  rw [map_act,map_ne_zero_iff _ φ.injective] at hx
  exact hb j x hx

theorem fixed (h : Least t c p b m M z) (hu : ∀ l i j, (p l).w i = (p l).w j)
    (f : ∀ l, A l → ℕ)
    (hn : ∀ l, Function.Injective (f l) ∧ (M l).BlockTriangular (f l) ∧ Normal (z l) (M l))
    (φ : K →+* K) (hc : ∀ j e, φ (c j e) = c j e) :
    ∀ l, φ.mapMatrix (M l) = M l := by
  let N := fun l => φ.mapMatrix (M l)
  have hf : Feasible t c p b m N z := by
    refine ⟨fun l => (map_det_ne φ M l).mpr (h.1.1 l),h.1.2.1,fun j x hx => h.1.2.2 j x ?_⟩
    rw [← map_ne_zero_iff _ φ.injective,← map_act]
    simpa only [hc] using hx
  intro l
  obtain ⟨hi,ht,hN⟩ := hn l
  apply unique hi ht hN _ _ (h.agree hf hu l)
  · intro i j hz
    change φ (M l i j) = _
    rw [hN i j hz,Matrix.one_apply]
    split <;> simp
  · rw [mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h.1.1 l)),Matrix.mul_one]

variable [Algebra K F]

theorem fixed_iff (desc : ∀ x : F, (∀ σ : F →ₐ[K] F, σ x = x) → x ∈ Set.range (algebraMap K F))
    (hu : ∀ l i j, (p l).w i = (p l).w j) :
    Passive t (fun j e => algebraMap K F (c j e)) p ↔ Passive t c p := by
  refine ⟨unmap _,fun h => ?_⟩
  by_contra hn
  obtain ⟨b,m,M,z,hb,hm⟩ := instability hn
  obtain ⟨N,w,f,hN,hf⟩ := hm.normalized hu
  have he (l : L) (i j : A l) : ∃ a : K, algebraMap K F a = N l i j := by
    apply desc
    intro σ
    have eq := fixed hN hu f hf σ.toRingHom (fun _ _ => σ.commutes _) l
    exact congrArg (fun H => H i j) eq
  choose P hP using he
  let Q : Moves K A := fun l => Matrix.of (P l)
  have ht (l : L) : (algebraMap K F).mapMatrix (Q l) = N l :=
    Matrix.ext (hP l)
  have hd (l : L) : (Q l).det ≠ 0 := (map_det_ne _ Q l).mp (ht l ▸ hN.1.1 l)
  refine hb.not_ge ((h Q hd w b ?_).trans hN.1.2.1)
  intro j x hx
  apply hN.1.2.2 j x
  rw [← funext ht,map_act]
  exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr hx

#print axioms Least.normalized
#print axioms fixed
#print axioms fixed_iff
end
end SmithMixed.Flag.Optimal
