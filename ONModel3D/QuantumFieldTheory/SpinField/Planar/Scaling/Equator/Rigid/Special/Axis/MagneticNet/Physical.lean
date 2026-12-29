module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Boost.Stabilizer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear.Strict

/-! At a supporting magnetic power, local magnetic multipliers and
separating frames on the physical plane suffice for wedge kinematics.
The two spatial axes, time evolution and all modular operators are
those of this same realizing grid. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open Equator.Loop.Time
open Light.Plane (nested_le origin localNet Hilbert)
open Light.Symmetry (stabilizer mem_stabilizer ambient Magnetic Frames)
open Recovery.Plane (Realization)
open Recovery.Plane.Embedding (j)
open Recovery.Plane.Cone.Physical (translation_vacuum)
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {q : ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure Q π X (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop)
    (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hq : 1 < q) (hhi : q < 3/2) (hy : 0 < line Q 1)
    (hd : ∀ y > (0:ℝ), line Q y ≤ line Q 1 * y ^ (-q))

local notation "Ω" => origin hν (nested_le U hv) (ht.mono_left hu)
local notation "N" => localNet hν (nested_le U hv) (ht.mono_left hu)
local notation "H" => Hilbert hν (nested_le U hv) (ht.mono_left hu)
local notation "J" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "G" => Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he

include hp hq hhi hy hd in
theorem physical_kinematics {D : VonNeumannAlgebra H}
    (m : Light.Symmetry.Magnetic Ω N J D) (f : Frames Ω N J D) :
    Nonempty (Kinematics G) :=
  Shear.actual (Trace.actual_grid hν hS ha hl hn hu hv ht he)
    (physical_modular r hν hS ha hl hn hu hv ht he hp hq hhi hy hd m f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
