import GrowthGauge
import GrowthDecompose

/-! Splitting a cyclic representation into its stable part and its
nilpotent part when the powers of ABC stabilize. No diagonalizability
is assumed. -/

namespace GrowthGauge
open Matrix
open scoped ComplexOrder
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι 𝕜

theorem stable_projection (D : M) (ht : D.trace = 1)
    (hs : ∃ k : ℕ, D^(k+1) = D^k) :
    ∃ P : M, P * P = P ∧ D * P = P ∧ P * D = P ∧ P.trace = 1 ∧
      IsNilpotent (D * (1 - P)) := by
  obtain ⟨k,hk⟩ := hs
  let P := D^k
  have hd : D * P = P := (pow_succ' D k).symm.trans hk
  have he : P * D = P := (pow_succ D k).symm.trans hk
  have hp (m : ℕ) : D^m * P = P := by
    induction m with
    | zero => simp
    | succ m hm => rw [pow_succ, Matrix.mul_assoc, hd, hm]
  have hi : P * P = P := hp k
  have hn : IsNilpotent (D * (1 - P)) := by
    have hc : Commute D (1 - P) := (Commute.one_right D).sub_right
      (show Commute D P from hd.trans he.symm)
    refine ⟨k+1, ?_⟩
    rw [hc.mul_pow, hk, pow_succ' (1-P), ← Matrix.mul_assoc]
    change P * (1 - P) * _ = 0
    rw [Matrix.mul_sub, Matrix.mul_one, hi, sub_self, Matrix.zero_mul]
  refine ⟨P,hi,hd,he,?_,hn⟩
  have hx := (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
  rw [Matrix.mul_sub, Matrix.mul_one, hd, trace_sub, ht, sub_eq_zero] at hx
  exact hx.symm

structure Node (ι 𝕜 : Type*) [Fintype ι] [DecidableEq ι] [RCLike 𝕜] where
  k : Matrix ι ι 𝕜
  l : Matrix ι ι 𝕜
  retract : k * l * k = k
  tr : (k * l).trace = 1

namespace Node
variable (u : Node ι 𝕜)
def p : M := u.l * u.k
def q : M := 1 - u.p
def input : M := u.kᴴ * u.k + u.qᴴ * u.q

theorem kp : u.k * u.p = u.k := by rw [p, ← Matrix.mul_assoc, u.retract]
theorem pp : u.p * u.p = u.p := by
  change u.l * u.k * u.p = _
  rw [Matrix.mul_assoc, u.kp]; rfl
theorem qp : u.q * u.p = 0 := by rw [q, Matrix.sub_mul, Matrix.one_mul, u.pp, sub_self]
theorem qq : u.q * u.q = u.q := by
  change u.q * (1-u.p) = u.q
  rw [Matrix.mul_sub, Matrix.mul_one, u.qp, sub_zero]
theorem kq : u.k * u.q = 0 := by rw [q, Matrix.mul_sub, Matrix.mul_one, u.kp, sub_self]
theorem trace_p : u.p.trace = 1 := by rw [p, trace_mul_comm, u.tr]

theorem input_pd : u.input.PosDef := by
  have hh := (posSemidef_conjTranspose_mul_self u.k).add (posSemidef_conjTranspose_mul_self u.q)
  refine PosDef.of_dotProduct_mulVec_pos hh.isHermitian ?_
  intro v hv
  have he (A : M) : star v ⬝ᵥ (Aᴴ * A) *ᵥ v = star (A *ᵥ v) ⬝ᵥ A *ᵥ v := by
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
  rw [input, add_mulVec, dotProduct_add, he, he]
  by_cases hk : u.k *ᵥ v = 0
  · have hq : u.q *ᵥ v = v := by
      rw [q,p,sub_mulVec, one_mulVec, ← mulVec_mulVec, hk, mulVec_zero, sub_zero]
    rw [hq]
    exact add_pos_of_nonneg_of_pos (dotProduct_star_self_nonneg _)
      (dotProduct_star_self_pos_iff.mpr hv)
  · exact add_pos_of_pos_of_nonneg (dotProduct_star_self_pos_iff.mpr hk)
      (dotProduct_star_self_nonneg _)

theorem input_p : u.input * u.p = u.kᴴ * u.k := by
  rw [input, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, u.kp, u.qp,
    Matrix.mul_zero, add_zero]

structure Edge (v : Node ι 𝕜) (A : M) : Prop where
  along : u.k * A = v.k
  back : A * v.l = u.l

variable {u} {v : Node ι 𝕜}

theorem Edge.intertwine {A : M} (e : u.Edge v A) : u.q * A = A * v.q := by
  unfold q p
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc, e.along, ← Matrix.mul_assoc, e.back]

theorem Edge.transport {A : M} (e : u.Edge v A) {G : M} (hg : G.IsHermitian) (h : G * u.p = u.kᴴ * u.k) :
    Aᴴ * G * A = v.kᴴ * v.k + (A*v.q)ᴴ * G * (A*v.q) := by
  have h0 : G * A = u.kᴴ * v.k + G * (A*v.q) := by
    rw [← e.intertwine, q, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      ← Matrix.mul_assoc G u.p, h, Matrix.mul_assoc, e.along, add_sub_cancel]
  have hh : u.pᴴ * G = u.kᴴ * u.k := by
    have ha := congrArg Matrix.conjTranspose h
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hg.eq] using ha
  have ha : u.pᴴ * G * (A*v.q) = 0 := by
    rw [hh, Matrix.mul_assoc, ← Matrix.mul_assoc u.k, e.along, v.kq, Matrix.mul_zero]
  have he : (A*v.q)ᴴ * G * (A*v.q) = Aᴴ * G * (A*v.q) := by
    conv_lhs => lhs; lhs; rw [← e.intertwine, conjTranspose_mul, q]
    rw [conjTranspose_sub, conjTranspose_one, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc Aᴴ u.pᴴ G,
      Matrix.mul_assoc Aᴴ (u.pᴴ * G), ha, Matrix.mul_zero, sub_zero]
  rw [he, Matrix.mul_assoc, h0, Matrix.mul_add, ← Matrix.mul_assoc, ← conjTranspose_mul,
    e.along, ← Matrix.mul_assoc]


theorem nil_cycle {A : M} {w : Node ι 𝕜} {B C : M} (b : v.Edge w B) (c : w.Edge u C)
    (hn : IsNilpotent (A * (B * C) * u.q)) (t : 𝕜) :
    IsNilpotent ((t • (A*v.q)) * ((t • (B*w.q)) * (t • (C*u.q)))) := by
  have he : A*v.q * (B*w.q * (C*u.q)) = A*(B*C)*u.q := by
    rw [← Matrix.mul_assoc (A*v.q), Matrix.mul_assoc A v.q, ← Matrix.mul_assoc v.q,
      b.intertwine, Matrix.mul_assoc B w.q, w.qq]
    have hC : w.q * C = C * u.q := by exact c.intertwine
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc w.q, hC, Matrix.mul_assoc C u.q, u.qq]
  rw [← he] at hn
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  exact ((hn.smul t).smul t).smul t

end Node

theorem cycle {A B C : M} (ht : (A*(B*C)).trace = 1)
    (hs : ∃ k : ℕ, (A*(B*C))^(k+1) = (A*(B*C))^k) :
    ∃ u v w : Node ι 𝕜, u.Edge v A ∧ v.Edge w B ∧ w.Edge u C ∧
      IsNilpotent (A * (B*C) * u.q) := by
  obtain ⟨P,hi,hd,he,hp,hn⟩ := stable_projection _ ht hs
  have hk (K L : M) (hkl : K * L = P) (hpk : P * K = K) :
      K * L * K = K ∧ (K * L).trace = 1 := by rw [hkl]; exact ⟨hpk,hp⟩
  have h1 := hk (P*A) (B*C*P) (by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc P A, he, hi]) (by
    rw [← Matrix.mul_assoc, hi])
  have h2 := hk (P*(A*B)) (C*P) (by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc P (A*B), Matrix.mul_assoc A, he, hi]) (by
    rw [← Matrix.mul_assoc, hi])
  let u : Node ι 𝕜 := ⟨P,P,by rw [hi,hi],by rw [hi,hp]⟩
  let v : Node ι 𝕜 := ⟨P*A,B*C*P,h1.1,h1.2⟩
  let w : Node ι 𝕜 := ⟨P*(A*B),C*P,h2.1,h2.2⟩
  refine ⟨u,v,w,⟨rfl,?_⟩,⟨?_,?_⟩,⟨?_,rfl⟩,?_⟩
  · exact (Matrix.mul_assoc A (B*C) P).symm.trans hd
  · exact Matrix.mul_assoc P A B
  · exact (Matrix.mul_assoc B C P).symm
  · change P * (A*B) * C = P
    rw [Matrix.mul_assoc, Matrix.mul_assoc, he]
  · change IsNilpotent (A*(B*C)*(1-P*P))
    rwa [hi]

#print axioms cycle
end
end GrowthGauge
