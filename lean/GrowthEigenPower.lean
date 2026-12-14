import GrowthEigen

/-! All positive power traces from the eigenvalue deletion identity. -/
namespace GrowthEigen
open Matrix Polynomial
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

theorem power_zero (D : M) (h : nz D = 0) (k : ℕ) : (D^(k+1)).trace = 0 := by
  rw [trace_eq_sum_roots_charpoly]
  refine Multiset.sum_eq_zero fun z hz => ?_
  have hr := mem_spectrum_of_isRoot_charpoly
    ((mem_roots (D^(k+1)).charpoly_monic.ne_zero).mp hz)
  rw [spectrum.map_pow_of_pos D (Nat.succ_pos k)] at hr
  obtain ⟨w,hw,rfl⟩ := hr
  have hw0 : w = 0 := by
    by_contra hn
    have hm : w ∈ nz D := Multiset.mem_filter.mpr ⟨(mem_roots D.charpoly_monic.ne_zero).mpr
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hw),hn⟩
    simp [h] at hm
  simp [hw0]

theorem power_drop (D P : M) (z : ℂ) (hp : P*P = P) (ht : P.trace = 1)
    (he : D*P = z • P) (k : ℕ) :
    (D^(k+1)).trace = z^(k+1) + (((1-P)*D)^(k+1)).trace := by
  let Y := (1-P)*D
  have hy : Y*P = 0 := by
    unfold Y
    rw [Matrix.mul_assoc,he,Matrix.mul_smul,Matrix.sub_mul,Matrix.one_mul,hp,sub_self,smul_zero]
  have hw (j : ℕ) : Y^(j+1) = (1-P)*D^(j+1) := by
    induction j with
    | zero => simp [Y]
    | succ j ih =>
      have hz : Y^(j+1)*P = 0 := by
        rw [pow_succ,Matrix.mul_assoc,hy,Matrix.mul_zero]
      rw [pow_succ Y (j+1),show Y^(j+1)*Y = Y^(j+1)*D from by
          change Y^(j+1)*((1-P)*D) = _
          rw [← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,hz,sub_zero],
        ih,Matrix.mul_assoc,pow_succ D (j+1)]
  have hu (j : ℕ) : D^j * P = z^j • P := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,Matrix.mul_assoc,he,Matrix.mul_smul,ih,smul_smul,mul_comm z,pow_succ]
  change _ = _ + (Y^(k+1)).trace
  rw [hw,Matrix.sub_mul,Matrix.one_mul,trace_sub,trace_mul_comm P,hu,trace_smul,ht,
    smul_eq_mul,mul_one]
  ring

theorem trace_power (D : M) (k : ℕ) :
    (D^(k+1)).trace = ((nz D).map (fun z => z^(k+1))).sum := by
  suffices ∀ (m : ℕ) (D : M), (nz D).card ≤ m →
      (D^(k+1)).trace = ((nz D).map (fun z => z^(k+1))).sum from this _ D le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro D hm
    by_cases hz : nz D = 0
    · simp [power_zero D hz,hz]
    obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero hz
    obtain ⟨x,hx,he⟩ := unit_eigen D z hz
    have hd := root_drop D x z (Multiset.mem_filter.mp hz).2 hx he
    rw [hd,Multiset.card_add,Multiset.card_singleton] at hm
    have hp : (x*xᴴ)*(x*xᴴ) = x*xᴴ := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc xᴴ,unit x hx,Matrix.one_mul]
    have ht : (x*xᴴ).trace = 1 := by rw [trace_mul_comm,unit x hx]; simp
    have hv : D*(x*xᴴ) = z • (x*xᴴ) := by rw [← Matrix.mul_assoc,he,Matrix.smul_mul]
    rw [power_drop D (x*xᴴ) z hp ht hv k,hd,Multiset.map_add,Multiset.sum_add,
      Multiset.map_singleton,Multiset.sum_singleton,
      ih (nz ((1-x*xᴴ)*D)).card (by omega) _ le_rfl]

#print axioms trace_power
end
end GrowthEigen
