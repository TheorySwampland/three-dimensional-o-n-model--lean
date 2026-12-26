module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Road

/-! All primary and shifted words have uniformly bounded transport data under the physical degree bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram Four.Stream
open Leaf (Side corner)

variable {N : ℕ+} {V E : Type} {G : Graph N V E}
open Finset

variable [Fintype E] [DecidableEq V]

theorem shifted_lift (G : Graph N V E) (p r : Bool) (i : Side E) :
    Lift G {corner G.u G.v i} (incident G (corner G.u G.v i))
      (corner G.u G.v i) 1 (shifted G p r i) 24 := by
  refine ⟨incident_cover G _, mem_singleton_self _,
    ((true, Leaf.k i), !r) :: road p i, ?_, ?_, ?_⟩
  · rw [List.length_cons]
    have := road_length p i
    omega
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact bond_active G i true
    exact road_active G p i ha
  · rw [route_cons, ← mul_assoc, ← route_road G p i]
    cases r <;> simp [shifted]

variable [DecidableEq E]

theorem side_family (hd : Fill.Degree G) {ξ : Side E → XY.Charge (Table V E)}
    (h : ∀ i, Lift G {corner G.u G.v i} (incident G (corner G.u G.v i))
      (corner G.u G.v i) 1 (ξ i) 24) :
    Family G ξ 1 24 :=
  ⟨corner G.u G.v, fun i => {corner G.u G.v i}, fun i => incident G (corner G.u G.v i), h,
    fun i => by simp, fun i => (hd _).trans (by decide),
    fun i => (at_site_card hd i).trans (by decide), incident_count hd⟩

theorem primary_family (hd : Fill.Degree G) (p : Bool) :
    Family G (primary G p) 1 24 :=
  side_family hd (primary_lift G p)

theorem shifted_family (hd : Fill.Degree G) (p r : Bool) :
    Family G (shifted G p r) 1 24 :=
  side_family hd (shifted_lift G p r)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
