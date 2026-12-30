module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Commutant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Commute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Symmetry

/-! The space-time translations and the dilation of the physical space commute
with the symmetry group of the magnetic image. Hence they belong to the double
commutant of the invariant local operators. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Critical Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time
open Light.Plane (nested_le origin localNet Hilbert)
open Light.Symmetry (stabilizer mem_stabilizer ambient Magnetic)
open Recovery.Plane (Realization)
open Recovery.Plane.Embedding (j)
open Recovery.Plane.Cone.Physical (translation)
open Axis Axis.Dilation
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure Q π X (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "Ω" => origin hν (nested_le U hW) (ht.mono_left hu)
local notation "N" => localNet hν (nested_le U hW) (ht.mono_left hu)
local notation "H" => Hilbert hν (nested_le U hW) (ht.mono_left hu)
local notation "J" => j r hν hS ha hl hn hu (nested_le U hW) ht he
local notation "G" => Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he
local notation "T" => translation hν hW (ht.mono_left hu)

/-- Every symmetry fixing the magnetic image commutes with all space-time translations. -/
theorem translation_symmetric {D : VonNeumannAlgebra H} (m : Magnetic Ω N J D) (p) : Symmetric N J ((T).op p) := by
  intro u x
  have g := Trace.actual_grid hν hS ha hl hn hu hW ht he
  exact (MagneticNet.Null.grid_spatial_symmetry g u.val (m.fixed u.property)
    (mem_stabilizer.mp u.property).2
    (Light.Symmetry.parallel r hν hS ha hl hn hu hW ht he m u)).1 p x

/-- Every symmetry fixing the magnetic image preserves every open space-time region. -/
theorem stabilizer_region {D : VonNeumannAlgebra H} (m : Magnetic Ω N J D)
    (u : stabilizer N J) (O) (ho : IsOpen O) :
    conjugate u.val ((G).net.alg O) = (G).net.alg O := by
  have g := Trace.actual_grid hν hS ha hl hn hu hW ht he
  exact (MagneticNet.Null.grid_spatial_symmetry g u.val (m.fixed u.property)
    (mem_stabilizer.mp u.property).2
    (Light.Symmetry.parallel r hν hS ha hl hn hu hW ht he m u)).2 O ho

theorem dilation_symmetric {D : VonNeumannAlgebra H} (m : Magnetic Ω N J D)
    (h : StandardAt ((G).net.alg Dilation.forward) (G).vacuum) (s : ℝ) :
    Symmetric N J (dilation h s).toLinearIsometry.toContinuousLinearMap := by
  intro u x
  exact dilation_commute h (m.fixed u.property)
    (stabilizer_region r hν hS ha hl hn hu hW ht he m u _ forward_open) s x

/-- Every operator which commutes with the symmetry group of the physical space
belongs to the double commutant of the invariant local operators. -/
theorem physical_commute {D : VonNeumannAlgebra H} (m : Magnetic Ω N J D) {V : H →L[ℂ] H}
    (hV : Symmetric N J V) (C : H →L[ℂ] H) (hC : ∀ A ∈ invariant N J, A ∘L C = C ∘L A) :
    V ∘L C = C ∘L V :=
  hV.commute m (ambient hν hS ha hl hn hu hW ht he) hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
