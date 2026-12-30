module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Table.Supply

/-! The positive low-energy construction may use the calibrated
disk with only vacuum test states, on any given physical frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time.Light.Plane (nested_le Hilbert localNet origin)
open Equator.Plane.Bridge (Config)
open Equator.Rigid.Special.Axis.Dilation.Reality (plane)
open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Positive.Cross.Plane (State)
open Positive.Disk (Lattice size_pos)
open Positive.Disk.Cone (Realizes Member)
open Thermal.Exclusion.Detection.Positive (size)
open scoped Topology

variable {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {M : ℕ → ℕ} (hM : Tendsto (fun i => (M i : ℝ) / Real.exp (t i)) U (𝓝 1))
    (hpos : ∀ i, 0 < M i)

local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu

include hν hS ha hl hn hu hW ht he hM hpos in
theorem supply : Supply hν hW (τ) M := by
  intro P _ χ F j o hχ hF c hj ho hp b hb B hB A hA hc hact
  obtain ⟨t,h₁,_,h₂,_⟩ := lattice hν hS ha hl hn hu hW ht he hM hpos
    hχ hF c hj ho hp hb hB hA hc hact (v := fun _ _ => Positive.Disk.origin)
    (fun _ => rfl) (fun _ => ⟨o,c.vacuum ho⟩)
  exact ⟨t,h₁,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration
end
