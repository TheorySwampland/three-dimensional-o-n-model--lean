module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Cell.Scale
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic.Ring

/-! Differentiate the smooth physical window against the
piecewise constant spins, retaining the original cell convention. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Equator.Trace.Source.Local.Report.External
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Mesh.Root (nearest shiftedCell measurableSet_shiftedCell measurable_nearest)
open Mesh.Root.Pulse.Cell (shifted_integral shifted_iff)
open scoped Topology ContDiff Convolution

variable {ν : Grid.Law} {z : Spacing → Spacing} {n r : ℕ}
    {f : RealTest} {h D : ℝ} {X : Observable} {i : Fin 3} {d : Fin 2}
variable {a b : Spacing} {x : Point 2}

open Insertion (Frame kernel kernel_smooth kernel_compact)
variable {F : Frame}

theorem sampledSpin_local (a : Spacing) (d : Fin 2) (σ : SpinConfiguration 2) :
    LocallyIntegrable (sampledSpin a d σ) volume := by
  have hm : Measurable (sampledSpin a d σ) :=
    (measurable_of_countable (fun z => (σ z).val d)).comp (Collision.measurable_cell a)
  have hc : Continuous (fun _ : Point 2 => (1:ℝ)) := continuous_const
  refine hc.locallyIntegrable.mono hm.aestronglyMeasurable (.of_forall fun y => ?_)
  rw [norm_one]
  exact (PiLp.norm_apply_le _ d).trans_eq (norm_eq_of_mem_sphere _)

def partialKernel (ρ : ℝ) (i : Fin 3) (y : Point 2) :=
  fderiv ℝ (kernel ρ) y (Pi.single i 1)

theorem sensor_derivative (a : Spacing) (d : Fin 2) {ρ : ℝ} (hρ : 0 < ρ)
    (σ : SpinConfiguration 2) (x : Point 2) (i : Fin 3) :
    fderiv ℝ (fun y => sensor a d (kernel ρ) y σ) x (Pi.single i 1) =
      sensor a d (partialKernel ρ i) x σ := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let g := sampledSpin a d σ
  have hg : LocallyIntegrable g volume := sampledSpin_local a d σ
  have hk : ContDiff ℝ 1 (kernel ρ) := (kernel_smooth _).of_le (by simp)
  have hc := kernel_compact hρ
  have ht := hc.hasFDerivAt_convolution_right L hg hk x
  have hi := (hc.fderiv ℝ).convolutionExists_right (L.precompR (Point 2))
    hg (hk.continuous_fderiv (by simp)) x
  change fderiv ℝ (g ⋆[L,volume] kernel ρ) x (Pi.single i 1) = _
  rw [ht.fderiv,convolution]
  exact ContinuousLinearMap.integral_apply hi _

theorem point_sensor (F : Frame) (x : Point 2) :
    F.point x = (amp F.ν F.t)⁻¹ • sensor (spacing F.t) 0 (kernel F.ρ) x := by
  funext σ
  rw [Frame.point,Pi.smul_apply,smul_eq_mul,sensor,← integral_const_mul,
    ← integral_sub_left_eq_self (fun y => kernel F.ρ y *
      ((σ (Collision.cell (spacing F.t) (x-y))).val 0 / amp F.ν F.t)) volume x]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [sub_sub_cancel]
  change kernel F.ρ (x-y) * (sampledSpin (spacing F.t) 0 σ y / amp F.ν F.t) = _
  ring

def derivative (F : Frame) (x : Point 2) (i : Fin 3) : Observable :=
  fun σ => fderiv ℝ (fun y => F.point y σ) x (Pi.single i 1)

theorem derivative_sensor (hρ : 0 < F.ρ) (x : Point 2) (i : Fin 3) :
    derivative F x i = (amp F.ν F.t)⁻¹ • sensor (spacing F.t) 0 (partialKernel F.ρ i) x := by
  funext σ
  have hc := (kernel_compact hρ).hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (sampledSpin_local (spacing F.t) 0 σ) ((kernel_smooth _).of_le (by simp)) x
  have hd : DifferentiableAt ℝ (fun y => sensor (spacing F.t) 0 (kernel F.ρ) y σ) x :=
    hc.differentiableAt
  have he : (fun y => F.point y σ) =
      fun y => (amp F.ν F.t)⁻¹ * sensor (spacing F.t) 0 (kernel F.ρ) y σ := by
    funext y
    rw [point_sensor]
    rfl
  rw [derivative,he,(hd.hasFDerivAt.const_mul _).fderiv]
  exact congrArg ((amp F.ν F.t)⁻¹ * ·) (sensor_derivative _ _ hρ σ x i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
