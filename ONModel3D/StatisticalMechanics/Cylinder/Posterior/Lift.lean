module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Wire
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.OddPath

/-! Lift the physical edges of a periodic sign component away from the field vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open PhaseDiagram
open Scalar (cells Separated)
open Stiffness.Frozen (Wiring)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] {p : Site →+ T} {x y : T}
  {r R k : ℕ} {c u v : Site} {C B : Finset Site} {A : Finset (Finset Site)}
  {β δ : ℝ}

variable {D F ω o : Edge T → Bool}

def lifted (x : T) (p : Site →+ T) (o : Edge T → Bool) : Set LatticeBond :=
  {e | o (edge x p e) = true}

theorem descend (h : (Scalar.graph (lifted x p o)).Reachable u v) :
    ((wire p).graph o).Reachable (some (place x p u)) (some (place x p v)) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .rfl
  | @tail u v _ huv ih =>
    obtain ⟨e, he, hab⟩ := Scalar.graph_adj.mp huv
    have hr := (wire p).ends_reachable (e := edge x p e) he
    rw [fst_edge, snd_edge] at hr
    rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ih.trans hr
    exact ih.trans hr.symm

theorem neighbor (u : Site) {b : Option T}
    (ha : ((wire p).graph o).Adj (some (place x p u)) b) (hb : b ≠ none) :
    ∃ v, b = some (place x p v) ∧ (Scalar.graph (lifted x p o)).Adj u v := by
  obtain ⟨_,e,he,hh⟩ := ha
  rcases e with ⟨z,i⟩ | z
  · change (some (place x p u) = some z ∧ b = some (z + p (Pi.single i 1))) ∨
      (b = some z ∧ some (place x p u) = some (z + p (Pi.single i 1))) at hh
    rcases hh with ⟨hu,hv⟩ | ⟨hv,hu⟩
    · obtain rfl := Option.some.inj hu
      refine ⟨u + Pi.single i 1, by rw [place_step]; exact hv, ?_⟩
      exact Scalar.graph_mem_iff (e := (u,i)) |>.mpr he
    let v := u - Pi.single i 1
    have hu' : v + Pi.single i 1 = u := sub_add_cancel _ _
    have hv' : place x p v = z := by
      apply add_right_cancel (b := p (Pi.single i 1))
      rw [← place_step, hu']
      exact Option.some.inj hu
    refine ⟨v, by rw [hv',hv], ?_⟩
    have he' : (v,i) ∈ lifted x p o := by
      change o (.inl (place x p v,i)) = true
      rw [hv']
      exact he
    have hs := (Scalar.graph_mem_iff.mpr he').symm
    rw [target, hu'] at hs
    exact hs
  rcases hh with ⟨_,h⟩ | ⟨_,h⟩
  · exact (hb h).elim
  exact (Option.some_ne_none _ h).elim

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
end
