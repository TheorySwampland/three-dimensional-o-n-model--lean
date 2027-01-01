module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Program
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Limit

/-! Continuity through all finite arm readings implies continuity
of the retained coordinate. Translation does not have to be
continuous in the mass norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open QFTInfra.Foundation (Point)
open Network.Flow.Slot (Local Line point)
open Calibration.High
open scoped Ring

namespace Coordinate

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "W" => Table.Map X.F.Tone

variable {I : Type} {l : Filter I}

def feed : E →L[ℝ] Line (κ → ℝ) :=
  (Line.move 0 X.m.r).comp ((X.m.a • X.h.positive).comp Line.atom)

theorem feed_limit {x : I → E} {y : E} (hb : ∀ i, ‖x i‖ ≤ ‖y‖)
    (h : ∀ n, Tendsto (fun i => X.m.r ((X.m.a • X.h.advance n) (x i))) l
      (𝓝 (X.m.r ((X.m.a • X.h.advance n) y)))) :
    Tendsto (fun i => feed X (x i)) l (𝓝 (feed X y)) := by
  let L := (ContinuousLinearMap.compL ℝ E (Line E) (Line (κ → ℝ)) (Line.move 0 X.m.r)).comp
    ((ContinuousLinearMap.compL ℝ E (Line E) (Line E)).flip Line.atom)
  refine operator_limit (L.hasSum (positive_sum X.h X.m.a)) hb ?_
  intro n
  let j := (n:ℤ)+1
  let R := (Line.move j (1 : (κ → ℝ) →L[ℝ] κ → ℝ)).comp Line.atom
  have he (u : E) :
      L (Line.move j (X.m.a • X.h.advance n)) u =
      R (X.m.r ((X.m.a • X.h.advance n) u)) := by
    refine BoundedContinuousFunction.ext fun t => ?_
    change Line.move 0 X.m.r (Line.move j _ (Line.atom u)) t = Line.move j _ (Line.atom _) t
    rw [Line.move_apply,sub_zero,Line.move_apply,Line.atom_apply,Line.move_apply,Line.atom_apply]
    split <;> simp
  change Tendsto (fun i => L (Line.move j (X.m.a • X.h.advance n)) (x i)) l
    (𝓝 (L (Line.move j (X.m.a • X.h.advance n)) y))
  simp only [he]
  exact (R.continuous.tendsto _).comp (h n)

theorem query_limit {x : I → E} {y : E} (hb : ∀ i, ‖x i‖ ≤ ‖y‖)
    (h : ∀ n, Tendsto (fun i => X.m.r ((X.m.a • X.h.advance n) (x i))) l
      (𝓝 (X.m.r ((X.m.a • X.h.advance n) y)))) :
    Tendsto (fun i => X.m.Q (x i)) l (𝓝 (X.m.Q y)) := by
  let T := (X.m.a*B^3) • X.m.t
  let K := (state T X.m.f X.m.g X.m.D).comp ((Slot.denominator X.F (B^3) X.m.v)⁻¹ʳ)
  let H := -X.m.π.comp ((BoundedContinuousFunction.evalCLM ℝ (0:ℤ)).comp K)
  exact (H.continuous.tendsto _).comp (feed_limit X hb h)

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
