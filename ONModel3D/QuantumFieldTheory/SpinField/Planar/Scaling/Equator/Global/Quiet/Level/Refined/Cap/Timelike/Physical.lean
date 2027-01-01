module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Timelike.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Grid

/-! The time-translation comparison uses the original shift and
physical scale of the magnetic grid. They implement all horizontal
placements on the prescribed embedding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Timelike

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Rigid.Special.Axis
open Equator.Loop.Time
open Light.Plane (nested_le Hilbert)
open Planar.Recovery.Plane (Realization space)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Pressure (heat)
open Thermal.Dose.Transport.Physical (radial scaling inversion)
open Thermal.Dose.Transport.Physical.Mesh (Surface)
open Cap.Scalar (Test)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {Δ c s : ℝ}
    {r : Realization ρ ν.toMeasure Q π X (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n))}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {ha : Vanishing a} {hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q)}
    {hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2)}
    {hu : (U : Filter ℕ) ≤ atTop} {hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop}
    {ht : Tendsto t atTop atTop} {he : ∀ n, (a n).val = (Real.exp (t n))⁻¹}
    (f : Surface r hν hS ha hl hn hu hv ht he)
    (hp : p ≠ 0) (d : Scalar.Law Q c Δ)

local notation "J" => j r hν hS ha hl hn hu (nested_le U hv) ht he

open UniqueCFT.Geometry.Pulse (plane)

include hp in
theorem positioned (hc : Conformal (Magnetic.kernel Q) Δ) : Positioned f.speed d J := by
  intro w l b
  change (Planar.Recovery.Plane.Cone.Physical.translation hν hv (ht.mono_left hu)).op (plane w)
    (scaling f.speed (Real.log l.val) (J (Pose.near d w l.property b).wave)) = J b.wave
  rw [Pose.near,Filtered.dilation f hp d hc,
    Disk.translated r hν hS ha hl hn hu hv ht he d.conformal,
    Scalar.Test.offset_wave,Keeps.act_symm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Timelike
end
