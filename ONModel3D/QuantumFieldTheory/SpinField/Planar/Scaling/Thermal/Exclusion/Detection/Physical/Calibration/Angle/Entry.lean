module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Reduction

/-! Matrix units of the genuine digit algebra act on the interior
factor of the Haar product, with the prescribed change of digit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (area Row hit)
open Stiffness.Markov (level upper lower mirror reindex)
open Planar.Recovery.Plane.Sheet.Mirror (Gate)
open Thermal.Exclusion.Detection.Positive (square)
open Positive.Rank (bottom coord)
open scoped InnerProductSpace

variable {h : ℕ} {s t : Finset Bit} {x y : Row s}

open Thermal.Exclusion.Detection.Positive (prior)
open Positive.Rank (Patch)
open Positive.Disk (Exterior anchor extension extension_base attach)
open Positive.Cross.Plane (State)
open FixedCenter.Large.Projection (lift)
open Planar.Recovery.Plane.Sheet.Mirror (gate)
open ContinuousLinearMap (adjoint)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

def piece (hν : IsFreeBoundaryState betaChi ν) (x y : Row s) :=
  Equator.Loop.Time.Light.Edge.digit hν s (Matrix.single x y 1)

def entry (hh : 1 ≤ h) (x y : Row s) : Positive.Square.Map h :=
  (extension hh).reduce (realPlane hν (piece hν x y))

theorem entry_lift (hh : 1 ≤ h) (hs : Within h s) (B : Gate x y)
    (f : Positive.Test (Patch h)) :
    (∀ U : Exterior h, piece hν x y (upright hν (attach U (lift f))) =
      upright hν (attach U (entry hν hh x y (lift f)))) ∧
    ⇑(entry hν hh x y (lift f)) =ᵐ[prior (Patch h)] (cell hs x).indicator (f ∘ slide h B) := by
  obtain ⟨u,hu,he⟩ := restrict_attach hh (cell_measurable hs x) (f.comp (slide h B))
  have hv (U : Exterior h) : piece hν x y (upright hν (attach U (lift f))) =
      upright hν (attach U u) := (digit_attach hν hh hs B U f).trans (congrArg (upright hν) (hu U))
  have hf : entry hν hh x y (lift f) = u := by
    change adjoint (extension hh).base.toContinuousLinearMap
      (row hν (piece hν x y (upright hν
        ((extension hh).base.toContinuousLinearMap (lift f))))) = _
    rw [extension_base,hv,row_upright,← extension_base hh]
    exact (extension hh).return_base _
  rw [hf]
  exact ⟨hv,he⟩

theorem entry_attach (hh : 1 ≤ h) (hs : Within h s) (x y : Row s) (U : Exterior h)
    (w : Positive.Square.Space h) :
    piece hν x y (upright hν (attach U w)) =
      upright hν (attach U (entry hν hh x y w)) :=
  Positive.dense.induction_on (p := fun w =>
    piece hν x y (upright hν (attach U w)) = upright hν (attach U (entry hν hh x y w))) w
      (isClosed_eq (by fun_prop) (by fun_prop)) fun f => (entry_lift hν hh hs (gate x y) f).1 U

theorem entry_action (hh : 1 ≤ h) (hs : Within h s) (x y : Row s) :
    (extension hh).act (entry hν hh x y) = realPlane hν (piece hν x y) := by
  refine (extension hh).act_of_products (Positive.Disk.intertwines hh)
    (Positive.Disk.total hh) fun U w => ?_
  rw [realPlane_apply,entry_attach hν hh hs,row_upright]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle
end
