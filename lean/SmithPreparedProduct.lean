import SmithCriterion

/-! Additivity at two arbitrary attained minima is equivalent to one
residue support test at every vertex of the normalized product. -/
namespace SmithGauge
open Matrix Finset
open scoped NNReal
noncomputable section

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {v : Valuation K ℝ≥0} {owner : Half E → V} {r s : E → ℕ} {a : E → ℝ}
    {P Q : V → Type} [∀ x, Fintype (P x)] [∀ x, Fintype (Q x)]
    {X : Tables K owner r P} {Y : Tables K owner s Q} {M : Bonds K r} {N : Bonds K s}
    {T : Tables v.valuationSubring owner r P} {U : Tables v.valuationSubring owner s Q}
    {d : ∀ e, Fin (r e) → K} {f : ∀ e, Fin (s e) → K}
    {p : ∀ e, Price.Law (Fin (r e))} {q : ∀ e, Price.Law (Fin (s e))}
    {G : Moves K r} {H : Moves K s}

theorem Prepared.joined (hx : Prepared v owner r a X M G T d p)
    (hy : Prepared v owner s a Y N H U f q) (ha : ∀ e, 0 < a e)
    (i : ∀ x, P x) (j : ∀ x, Q x)
    (hi : evaluate owner r X M i ≠ 0) (hj : evaluate owner s Y N j ≠ 0) :
    Prepared v owner (r*s) a (joinTables owner r s X Y) (joinBonds r s M N)
      (joinMoves r s G H) (integralJoin v T U) (fun e => joinList (d e) (f e))
      (fun e => joinLaw (p e) (q e)) := by
  refine ⟨fun e _ => mul_ne_zero (hx.perfect e _) (hy.perfect e _),?_,
    fun e => join_gibbs v (hx.law e) (hy.law e),?_⟩
  · intro x
    obtain ⟨⟨j,y⟩,hy'⟩ := hx.unit x
    obtain ⟨⟨k,z⟩,hz⟩ := hy.unit x
    let l := splitLabels (Width owner r x) (Width owner s x)
    refine ⟨((j,k),l.symm (y,z)),?_⟩
    change v ((T x (j,(l (l.symm (y,z))).1) : K)*(U x (k,(l (l.symm (y,z))).2) : K)) = 1
    rw [Equiv.apply_symm_apply,map_mul,hy',hz,one_mul]
  · obtain ⟨A,b,hb,hM,hX,hA⟩ := hx.data
    obtain ⟨B,c,hc,hN,hY,hB⟩ := hy.data
    refine ⟨joinMoves r s A B,fun x => b x * c x,fun x => mul_ne_zero (hb x) (hc x),?_,?_,?_⟩
    · funext e
      unfold moveBonds joinBonds joinMoves
      rw [joint_pair]
      change join (moveBonds r M A e) (moveBonds s N B e) = _
      rw [hM,hN]
      exact join_diag _ _
    · funext x
      unfold move joinTables joinMoves
      rw [act_join]
      change joinTable _ _ (move owner r X A x) (move owner s Y B x) = _
      rw [hX,hY]
      funext k
      exact mul_mul_mul_comm _ _ _ _
    · rw [cost_join v owner r s a X Y M N ha i j hi hj,
        cost_join v owner r s a X Y M N ha i j hi hj,hA,hB]

theorem Prepared.add_iff (hx : Prepared v owner r a X M G T d p)
    (hy : Prepared v owner s a Y N H U f q)
    (hv : DenseLengths v) (hne : ∀ e, owner (e,false) ≠ owner (e,true))
    (ha : ∀ e, 0 < a e)
    (i : ∀ x, P x) (j : ∀ x, Q x)
    (hi : evaluate owner r X M i ≠ 0) (hj : evaluate owner s Y N j ≠ 0)
    (hg : ∀ L, cost v owner r a X M G ≤ cost v owner r a X M L)
    (hh : ∀ L, cost v owner s a Y N H ≤ cost v owner s a Y N L) :
    orbitInf v owner (r*s) a (joinTables owner r s X Y) (joinBonds r s M N) =
      orbitInf v owner r a X M + orbitInf v owner s a Y N ↔ ProductTest v T U p q := by
  have ht := (hx.iff hv hne ha).mpr hg
  have hu := (hy.iff hv hne ha).mpr hh
  have hp := hx.joined hy ha i j hi hj
  rw [hx.value ht,hy.value hu,← cost_join v owner r s a X Y M N ha i j hi hj]
  constructor
  · intro he
    have hz := (evaluate_join owner r s X Y M N i j).trans_ne (mul_ne_zero hi hj)
    have hmin := (hp.iff hv hne ha).mpr (fun L => he.ge.trans
      (orbitInf_bounds v owner (r*s) a _ _ ha _ hz L).2)
    intro x
    have heq : residueTable v (integralJoin v T U x) =
        joinTable (Width owner r x) (Width owner s x)
          (residueTable v (T x)) (residueTable v (U x)) := by
      funext k
      exact map_mul (IsLocalRing.residue v.valuationSubring) _ _
    rw [← heq]
    exact hmin.balance x
  · intro hb
    exact hp.value (certified_product v ht hu hb)

end
end SmithGauge
