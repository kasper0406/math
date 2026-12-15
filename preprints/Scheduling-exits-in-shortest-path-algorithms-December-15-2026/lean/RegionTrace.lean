import RegionStep
import RegionKey

namespace CycleSSSP.Region
noncomputable section
variable {V R : Type} (L X : Graph V) (P : Labels V) (g : V → R)

/-- An extraction records the vertex that realizes the chosen key.
Every tail that can already settle in that region is marked. -/
inductive Run : (V → Prop) → Labels V → List (V × ℝ) → Prop
  | start : Run (fun _ => False) P []
  | next {H F I J history x t} : Run H I history →
      (∀ z k, Offer L X H I z k → t ≤ k) → Offer L X H I x t →
      (∀ z, F z ↔ H z ∨ Batch L g I (g x) t z) →
      Compress (Add L X g I (g x) t) J → Run F J ((x,t)::history)

variable {L X P g} {H F : V → Prop} {I J : Labels V} {h : List (V × ℝ)}
    {t : ℝ} {x : V}

theorem invariant (nn : Nonneg (Full L X)) (run : Run L X P g H I h) :
    State L X P H I := by
  induction run with
  | start => exact init
  | next _ low _ mark a ih => exact update nn ih low mark a

theorem old (nn : Nonneg (Full L X)) (run : Run L X P g H I h)
    (m : (x,t) ∈ h) : H x ∧ ∃ c w, Opt L X P x c ∧ t = c+w ∧
      (∃ y, X x y w) ∧ ∀ y b, X x y b → w ≤ b := by
  induction run with
  | start => simp at m
  | next prev low win mark _ ih =>
    rcases List.mem_cons.mp m with e|p
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨c,w,_,k,o,le,eq,f,q⟩ := witness nn (invariant nn prev) low win
      exact ⟨(mark _).mpr (Or.inr ⟨rfl,c,k,le⟩),c,w,o,eq,f,q⟩
    · exact ⟨(mark _).mpr (Or.inl (ih p).1),(ih p).2⟩

theorem distinct (nn : Nonneg (Full L X)) (run : Run L X P g H I h) :
    (h.map Prod.fst).Nodup := by
  induction run with
  | start => simp
  | next prev _ win _ _ ih =>
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih⟩
    intro m
    obtain ⟨⟨v,u⟩,p,e⟩ := List.mem_map.mp m
    obtain ⟨_,_,_,fresh,_⟩ := win
    simp only at e
    subst v
    exact fresh (old nn prev p).1

theorem final_result (nn : Nonneg (Full L X)) (run : Run L X P g H I h)
    (stop : ∀ r k, ¬ ∃ v c p, g v = r ∧ I v c ∧ Price L X H v p ∧ k=c+p)
    (rows : ∀ x y w, L x y w → g x = g y) (x : V) (c : ℝ) :
    Known L I x c ↔ Opt L X P x c :=
  finish nn (invariant nn run) (fun u k o => stop (g u) k ((key rows _ _).mp ⟨u,rfl,o⟩))

#print axioms invariant
#print axioms old
#print axioms distinct
#print axioms final_result
end
end CycleSSSP.Region
