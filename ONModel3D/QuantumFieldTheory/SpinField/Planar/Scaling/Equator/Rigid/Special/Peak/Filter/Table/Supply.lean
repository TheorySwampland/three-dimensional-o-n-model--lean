module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Cone.Heat

/-! A positive contraction of the physical disk represented by a signed
lattice action on the prescribed frame, with its positive reference data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration

open Filter MeasureTheory NonGaussian
open Equator.Plane.Bridge (Config)
open Equator.Loop.Time.Light.Plane (nested_le Hilbert localNet origin)
open Equator.Rigid.Special.Axis.Dilation.Reality (plane)
open Equator.Rigid.Special.Axis.Purity (Realizes)
open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Positive.Disk (Lattice)

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "Θ" => plane hν (nested_le U hW) ht
local notation "Ω" => origin hν (nested_le U hW) ht

/-- Arbitrary real fibers are allowed, including those with no marked
subspace. Only the action on the vacuum will be used. -/
def Supply (N : ℕ → ℕ) : Prop :=
  ∀ (P : Fiber.{0,0}) [CompleteSpace P.E] (χ : P.Charge) (F : Frame P (U : Filter ℕ))
    (j : P.E → H) (o : P.E),
    Mixing.Order P χ → Mixing.PositivePlane F → Coordinates hν hW ht F j →
    Realizes (Θ) P j → j o = Ω → (∀ x ∈ P.positive, j x ∈ Thermal.Dose.Transport.Physical.upper hν hW ht) →
    ∀ b > (0:ℝ), ∀ B ∈ localNet hν (nested_le U hW) ht (Metric.ball 0 b),
      ∀ X : P.E →L[ℝ] P.E, ‖X‖ ≤ 1 → (∀ x ∈ P.positive, X x ∈ P.positive) →
        (∀ x, j (X x) = B (j x)) →
          ∃ r : Lattice U N b P χ, r.frame = F ∧ r.action = X

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration
end
