module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Pullback
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Step

/-! Act on the full cell test record by the same signed permutations as on magnetic fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)


open Finset
variable {Φ : Point 2 → Point 2} {w : Point 2 → ℝ} {g : Index → SpinTest 2}

open Recovery.Letter.Restart.Symmetry (Group3 point point_linear spin site)
open Meet.Restart.Tagged.Omit (transform spatial internal)
variable {G C : Group3} {Ψ : Point 2 → Point 2} {v : Point 2 → ℝ}
    {q : Index → SpinTest 2} {x : Point 2}

def turnTest (G : Group3) (f : SpinTest 2) := spatial G.1 (internal G.2 f)

theorem turn_value (G : Group3) (f : SpinTest 2) (x : Point 2) :
    turnTest G f x = spin G.2 (f ((point_linear G.1).symm x)) := rfl

theorem turn_zero (G : Group3) (i : Index) (x : Point 2) (hx : x ∉ core (1/2)) :
    turnTest G i.val x = 0 := by
  rw [turn_value,i.property.2 _ (by
    change ¬ ‖(point_linear G.1).symm x‖ ≤ 1/2
    rw [LinearIsometryEquiv.norm_map]
    exact hx),map_zero]

def turnIndex (G : Group3) (i : Index) : Index :=
  ⟨turnTest G i.val,by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1/2)) ?_
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => hx (turn_zero G i x h.not_ge),turn_zero G i⟩

theorem turned (G : Group3) (i : Index) (x : Point 2) :
    (turnIndex G i).val (point_linear G.1 x) = spin G.2 (i.val x) := by
  change turnTest G _ _ = _
  rw [turn_value,LinearIsometryEquiv.symm_apply_apply]

theorem turned_core (C : Group3) (hx : x ∈ core (1/2)) : point_linear C.1 x ∈ core (1/2) := by
  change ‖point_linear C.1 x‖ ≤ 1/2
  rw [LinearIsometryEquiv.norm_map]
  exact hx

theorem core_preimage (C : Group3) (hx : x ∈ core (1/2)) :
    ∃ y ∈ core (1/2), point_linear C.1 y = x := by
  refine ⟨(point_linear C.1).symm x,?_,LinearIsometryEquiv.apply_symm_apply ..⟩
  change ‖(point_linear C.1).symm x‖ ≤ 1/2
  rw [LinearIsometryEquiv.norm_map]
  exact hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
