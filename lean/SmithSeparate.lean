import SmithProbe

/-! A one-edge partition gives a matrix factorization at the cut for
every replacement of that bond. The two outside matrices are fixed. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (v : Valuation K ℝ≥0) (owner : Half E → V) (r : E → ℕ) (p : E → ℝ)
    {Q : V → Type} [∀ x, Fintype (Q x)] (T : Tables K owner r Q) (M : Bonds K r)


structure Separates (e : E) (side : V → Bool) : Prop where
  left : side (owner (e,false)) = true
  right : side (owner (e,true)) ≠ true
  other : ∀ f, f ≠ e → side (owner (f,false)) = side (owner (f,true))

def splice (side : V → Bool) (a b : ∀ x, Q x) : ∀ x, Q x :=
  fun x => if side x then a x else b x

/-- Two independent groups of labels, with all dependencies kept in the types. -/
private theorem divide {D : Type} [Fintype D] [DecidableEq D] {m : D → ℕ}
    (l : D → Prop) [DecidablePred l] (d : ∀ x, Fin (m x)) :
    ∃ L R : (((∀ x, Fin (m x)) → K) → K), ∀ f g : (∀ x, Fin (m x)) → K,
      (∀ a b, (∀ x, l x → a x = b x) → f a = f b) →
      (∀ a b, (∀ x, ¬ l x → a x = b x) → g a = g b) →
      (∑ z, f z * g z) = L f * R g := by
  let e := Equiv.piEquivPiSubtypeProd l (fun x => Fin (m x))
  refine ⟨fun f => ∑ a, f (e.symm (a,(e d).2)),fun g => ∑ b, g (e.symm ((e d).1,b)),
    fun f g hf hg => ?_⟩
  rw [← Equiv.sum_comp e.symm (fun z => f z * g z),Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => congrArg₂ (· * ·) (hf _ _ ?_) (hg _ _ ?_)
  · intro x hx
    simp [e,Equiv.piEquivPiSubtypeProd,hx]
  · intro x hx
    simp [e,Equiv.piEquivPiSubtypeProd,hx]

def exterior (e : E) (S : V → Prop) [DecidablePred S] (a : ∀ x, Q x) (σ : Label r) :=
  (∏ x with S x, T x (a x,fun h => σ h.val)) *
    ∏ f ∈ univ.erase e with S (owner (f,false)), M f (σ (f,false)) (σ (f,true))

variable {e : E} {side : V → Bool}

omit [∀ x, Fintype (Q x)] [DecidableEq V] in
theorem exterior_congr (hc : Separates owner e side)
    (S : V → Prop) [DecidablePred S] (hs : ∀ x y, side x = side y → S x → S y)
    (a : ∀ x, Q x) (σ δ : Label r) (he : ∀ h, S (owner h) → σ h = δ h) :
    exterior owner r T M e S a σ = exterior owner r T M e S a δ := by
  unfold exterior
  congr 1
  · refine prod_congr rfl fun x hx => ?_
    have ht (h : Ends owner x) : σ h.val = δ h.val :=
      he _ (h.property.symm ▸ (mem_filter.mp hx).2)
    simp only [ht]
  · refine prod_congr rfl fun f hf => ?_
    obtain ⟨h,hf⟩ := mem_filter.mp hf
    rw [he (f,false) hf,he (f,true) (hs _ _ (hc.other f (mem_erase.mp h).1) hf)]

omit [∀ x, Fintype (Q x)] [DecidableEq V] in
theorem splice_expand (side : V → Bool) (a b : ∀ x, Q x) (Z : Matrix (Fin (r e)) (Fin (r e)) K) :
    evaluate owner r T (Function.update M e Z) (splice side a b) =
    ∑ σ : Label r,
      exterior owner r T M e (fun x => side x = true) a σ *
        exterior owner r T M e (fun x => ¬side x = true) b σ *
          Z (σ (e,false)) (σ (e,true)) := by
  unfold evaluate
  refine sum_congr rfl fun σ _ => ?_
  have h₁ : (∏ x, T x (splice side a b x,fun h => σ h.val)) =
      (∏ x with side x = true, T x (a x,fun h => σ h.val)) *
      ∏ x with ¬side x = true, T x (b x,fun h => σ h.val) := by
    rw [← prod_filter_mul_prod_filter_not univ (fun x => side x = true)]
    congr 1
    · exact prod_congr rfl fun x hx => by simp [splice,(mem_filter.mp hx).2]
    · exact prod_congr rfl fun x hx => by simp [splice,(mem_filter.mp hx).2]
  have h₂ : (∏ f, Function.update M e Z f (σ (f,false)) (σ (f,true))) =
      Z (σ (e,false)) (σ (e,true)) * ∏ f ∈ univ.erase e, M f (σ (f,false)) (σ (f,true)) := by
    rw [← mul_prod_erase _ _ (mem_univ e),Function.update_self]
    congr 1
    exact prod_congr rfl fun f hf => by rw [Function.update_of_ne (mem_erase.mp hf).1]
  rw [h₁,h₂,← prod_filter_mul_prod_filter_not (univ.erase e)
    (fun f => side (owner (f,false)) = true)]
  unfold exterior
  ring

variable {m : ℕ}

def panel (side : V → Bool) (a b : Fin m → ∀ x, Q x) :=
  Matrix.of fun i j => evaluate owner r T M (splice side (a i) (b j))

omit [∀ x, Fintype (Q x)] [DecidableEq V] in
private theorem exterior_bonds (S : V → Prop) [DecidablePred S] (a : ∀ x, Q x)
    (σ : Label r) (W : Bonds K r) (h : ∀ f, f ≠ e → S (owner (f,false)) → M f = W f) :
    exterior owner r T M e S a σ = exterior owner r T W e S a σ := by
  unfold exterior
  congr 1
  refine prod_congr rfl fun f hf => ?_
  obtain ⟨hf,hs⟩ := mem_filter.mp hf
  rw [h _ (mem_erase.mp hf).1 hs]

omit [∀ x, Fintype (Q x)] [DecidableEq V] in
theorem panel_factor (hc : Separates owner e side) (hr : ∀ f, 0 < r f) (m : ℕ) :
    ∃ (L : Bonds K r → (Fin m → ∀ x, Q x) → Matrix (Fin m) (Fin (r e)) K)
      (R : Bonds K r → (Fin m → ∀ x, Q x) → Matrix (Fin (r e)) (Fin m) K),
    (∀ W a b, panel owner r T W side a b = L W a * W e * R W b) ∧
    (∀ W W', (∀ f, f ≠ e → side (owner (f,false)) = true → W f = W' f) → L W = L W') ∧
    (∀ W W', (∀ f, f ≠ e → side (owner (f,false)) = false → W f = W' f) → R W = R W') := by
  let l (h : Half E) := side (owner h) = true
  let _ : DecidablePred l := fun h => inferInstanceAs (Decidable (side (owner h) = true))
  obtain ⟨U,W,hw⟩ := divide (K:=K) (m:=fun h : Half E => r h.1) l
    (fun h => ⟨0,hr h.1⟩)
  let f (N : Bonds K r) (a : ∀ x, Q x) (k : Fin (r e)) (σ : Label r) :=
    if σ (e,false) = k then exterior owner r T N e (fun x => side x = true) a σ else 0
  let g (N : Bonds K r) (b : ∀ x, Q x) (k : Fin (r e)) (σ : Label r) :=
    if σ (e,true) = k then exterior owner r T N e (fun x => ¬side x = true) b σ else 0
  refine ⟨fun N a => Matrix.of fun i k => U (f N (a i) k),
    fun N b => Matrix.of fun t j => W (g N (b j) t),?_,?_,?_⟩
  · intro N a b
    ext i j
    have he (k t : Fin (r e)) :
        U (f N (a i) k) * W (g N (b j) t) = ∑ σ, f N (a i) k σ * g N (b j) t σ := by
      refine (hw _ _ ?_ ?_).symm
      · intro σ δ hd
        unfold f
        rw [hd _ hc.left,exterior_congr owner r T N hc _
          (fun _ _ h h' => h.symm.trans h') (a i) σ δ hd]
      · intro σ δ hd
        unfold g
        rw [hd _ hc.right,exterior_congr owner r T N hc _
          (fun _ _ h h' he => h' (h.trans he)) (b j) σ δ hd]
    have hx := splice_expand owner r T N (e:=e) side (a i) (b j) (N e)
    rw [Function.update_eq_self] at hx
    rw [panel,Matrix.of_apply,hx,Matrix.mul_assoc,Matrix.mul_apply]
    simp only [Matrix.of_apply,Matrix.mul_apply,mul_sum]
    have hsum (k t : Fin (r e)) : U (f N (a i) k) * (N e k t * W (g N (b j) t)) =
        ∑ σ, f N (a i) k σ * g N (b j) t σ * N e k t := by
      rw [← sum_mul,← he]; ring
    simp_rw [hsum]
    conv_rhs => arg 2; ext k; rw [sum_comm]
    rw [sum_comm (s:=univ) (t:=univ)
      (f:=fun k (σ : Label r) => ∑ t, f N (a i) k σ * g N (b j) t σ * N e k t)]
    refine sum_congr rfl fun σ _ => ?_
    simp [f,g,ite_mul,mul_ite]
  · intro X Y h
    funext a
    ext i k
    simp only [Matrix.of_apply]
    apply congrArg U
    funext σ
    unfold f
    rw [exterior_bonds owner r T X _ _ σ Y h]
  · intro X Y h
    funext b
    ext t j
    simp only [Matrix.of_apply]
    apply congrArg W
    funext σ
    unfold g
    rw [exterior_bonds owner r T X (e:=e) (fun x => ¬side x = true) _ σ Y
      (fun z hz hs => h z hz (by simpa using hs))]

omit [∀ x, Fintype (Q x)] [DecidableEq V] in
/-- Both outside matrices are independent of the replacement Z. -/
theorem cut_factor (hc : Separates owner e side) (hr : ∀ f, 0 < r f)
    (a b : Fin (r e) → ∀ x, Q x) :
    ∃ L R : Matrix (Fin (r e)) (Fin (r e)) K, ∀ Z : Matrix (Fin (r e)) (Fin (r e)) K,
      (Matrix.of fun i j => evaluate owner r T (Function.update M e Z)
        (splice side (a i) (b j))) = L * Z * R := by
  obtain ⟨L,R,hp,hl,hr'⟩ := panel_factor owner r T hc hr (r e)
  refine ⟨L M a,R M b,fun Z => ?_⟩
  change panel owner r T (Function.update M e Z) side a b = _
  rw [hp,Function.update_self,
    hl (Function.update _ _ _) M (fun f hf _ => Function.update_of_ne hf _ _),
    hr' (Function.update _ _ _) M (fun f hf _ => Function.update_of_ne hf _ _)]

end
end SmithGauge
