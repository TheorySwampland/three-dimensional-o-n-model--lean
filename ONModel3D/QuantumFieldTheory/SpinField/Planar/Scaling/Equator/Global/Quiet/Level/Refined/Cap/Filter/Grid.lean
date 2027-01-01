module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Reality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cayley.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Rotation.Actual

/-! The physical inversion and dilation are read on the same
realization as the scalar law, with no change of Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered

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

include hp in
theorem reflect (b : Test Q c) :
    (inversion f.speed).act (J b.wave) = J (Cayley.radial d b).wave := by
  have h := Disk.physical_radius r hν hS ha hl hn hu hv ht he hp d.scales d.conformal
    f.kinematics f.disks f.rays one_pos b.wave
  rw [Disk.Path.j_star,Quest.real_wave,Corner.mirror_radius f.space f.speed one_pos,
    Real.log_one,mul_zero,(scaling f.speed).zero,
    Disk.Rotation.centred d.scales d.conformal d.plane one_pos,Scalar.Test.circle_wave] at h
  exact h

include hp in
theorem dilation (hc : Conformal (Magnetic.kernel Q) Δ) (b : Test Q c) (hs : 0 < s) :
    scaling f.speed (Real.log s) (J (b.resize d.scales hs).wave) = J b.wave := by
  rw [Disk.physical_scaling r hν hS ha hl hn hu hv ht he hp d.scales hc
    f.kinematics f.disks f.rays f.space f.speed hs,Scalar.Test.resize_wave,Keeps.act_symm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered
end
