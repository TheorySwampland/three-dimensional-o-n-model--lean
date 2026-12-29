module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Rail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Actual

/-! The physical ground state of a vanishing mesh sequence has translations
and rotations with positive energy. Its kinematics and the disk and ray laws
therefore give the dilation of the net and of its restriction to the plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open Critical Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time
open Light.Plane (nested_le)
open Lower.Symmetry.Flip (swap)
open Recovery.Plane.Cone.Physical (translation translation_vacuum)
open MagneticNet UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Entropy.Sweep (PlanarMap)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "G" => Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he
local notation "T" => translation hν hW (ht.mono_left hu)

/-- Rotations of the physical net act geometrically on regions and on translations. -/
theorem physical_space (K : Kinematics G) : ∃ V, Space G T V := by
  let g := Trace.actual_grid hν hS ha hl hn hu hW ht he
  have hv := translation_vacuum hν hW (ht.mono_left hu)
  have hs := Null.spectrum hν hW (ht.mono_left hu)
  have hb := (Null.translate g.covariant hv hs).1
  refine exists_space g.covariant hv hs (Swap.implements g)
    (LinearIsometryEquiv.ext (swap.shift_twice hν hW (ht.mono_left hu))) g.rail fun r hr => ?_
  refine ⟨?_, hb r hr, K.boost_image r hr, fun _ => Turn.isOpen_boost_image hr⟩
  have h := unitary_vacuum g.surface.base.1 g.surface.base.2 (Real.log r)
  rwa [← boostAt_eq g.surface.base] at h

/-- The modular group of the future cone dilates the physical net. -/
theorem physical_dilates (K : Kinematics G) (hD : DiskLaw G) (hY : Rays G) :
    ∃ h : Speed G T, Dilates G T (dilation h.future) := by
  obtain ⟨V,hV⟩ := physical_space hν hS ha hl hn hu hW ht he K
  have hP := Trace.Grid.propagates (Trace.actual_grid hν hS ha hl hn hu hW ht he)
  exact ⟨hV.speed K hD hP hY, hV.dilates K hD hP hY⟩

/-- Every dilation of the plane is implemented on the physical plane net. -/
theorem physical_planar (K : Kinematics G) (hD : DiskLaw G) (hY : Rays G) (s : ℝ) (hs : 0 < s) :
    PlanarMap (G).vacuum (planeNet (G).net) (planeNet (G).net) (fun x => s • x) := by
  obtain ⟨_,h⟩ := physical_dilates hν hS ha hl hn hu hW ht he K hD hY
  exact h.planar s hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
