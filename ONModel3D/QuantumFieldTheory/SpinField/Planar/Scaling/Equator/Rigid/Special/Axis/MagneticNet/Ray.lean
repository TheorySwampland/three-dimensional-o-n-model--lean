module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import Mathlib.MeasureTheory.Function.Jacobian
import UniqueCFT.Conformal.WordVacuum

/-! On a quiet physical net the opening of disks and the removal of ray
heights both follow from the saturated arms at almost every radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Filter MeasureTheory StatisticalMechanics NonGaussian Real Set
open Loop.Time Loop.Time.Recovery
open Light.Plane (nested nested_le Hilbert)
open Recovery.Plane.Cone.Physical (translation_vacuum)
open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Entropy.Sector (Rays)
open scoped Topology

/-- A property of almost every logarithmic radius holds at almost every radius. -/
theorem ae_radius {P : ℝ → Prop} (h : ∀ᵐ s : ℝ, P (exp s)) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), P r := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine ae_iff.mpr (measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume Real.differentiable_exp.differentiableOn (ae_iff.mp h)))
  intro r hr
  obtain ⟨hr,hp⟩ := not_forall.mp hr
  have he : exp (log r) = r := exp_log hr
  exact ⟨log r,by rwa [mem_ofPred_eq,he],he⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {α p c γ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "G" => Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he

/-- The same quiet realization gives the four-corner disk law and the ray law. -/
theorem quiet_laws (K : Kinematics G) (hq : Calm (Plane.entropy ν) α p c γ t) :
    DiskLaw G ∧ Rays G := by
  let : TopologicalSpace.SeparableSpace (Hilbert hν (nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht he
  let q := Disk.source hν hS ha hl hn hu hW ht he K
  have hs := Ray.saturated q hq hν hu (nested_le U hW)
  constructor
  · refine Disk.disk_law hν hS ha hl hn hu hW ht he K (ae_radius (hs.mono fun s h => ?_))
    exact Ray.opening_of_unit h.1 (Transfer.constant_arm_tests q (exp_pos s))
  · exact Ray.rays_of_unit (Trace.Grid.covariant (Trace.actual_grid hν hS ha hl hn hu hW ht he)) K
      (q.cut hν (ht.mono_left hu) (nested_le U hW))
      (UniqueCFT.Entropy.PulseWord.Algebra.vacuum q.unit) q.planar q.reflect
      (hs.mono fun _ h => h.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
