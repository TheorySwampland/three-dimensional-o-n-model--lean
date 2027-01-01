module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Region

/-! The vector of finitely many weighted probabilities lands in the original linear image, with no bound on the approximating graph functionals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe

open MeasureTheory Filter Finset Critical
open Recovery.Strong.Magnetic (Window info)
open Recovery.Strong.Exterior (Cylinder)
open Stress.Shear.Net.Law (inner_toLp integral_mul_eq_zero memLp_exp memLp_power)
open Thermal.Bond (Magnetic probe)
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Classical
variable {U : Set (Point 2)} {μ : FieldLaw 2} (hm : FirstZero.RegularLaw μ)
variable {ι : Type} [Fintype ι] {Y : ι → Field 2 → ℝ} (hY : ∀ i, MemLp (Y i) 2 μ.toMeasure)
    (A : Submodule ℝ (ι → ℝ))

def moment (μ : FieldLaw 2) (Y : ι → Field 2 → ℝ) (Z : Field 2 → ℝ) :=
  fun i => ∫ ω, Y i ω * Z ω ∂μ.toMeasure

def signal : Magnetic μ →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i => innerSL ℝ ((hY i).toLp _)

omit [Fintype ι] in
theorem signal_toLp {Z : Field 2 → ℝ} (h : MemLp Z 2 μ.toMeasure) :
    signal hY (h.toLp _) = moment μ Y Z := by
  funext i
  change ⟪(hY i).toLp _,h.toLp Z⟫_ℝ = _
  rw [inner_toLp]
  exact integral_congr_ae ((hY i).coeFn_toLp.mono fun _ hω => congrArg (· * _) hω)

include hY hm in
theorem recover (hp : ∀ (f : Window U) (n : ℕ), moment μ Y (fun ω => (ω f.val)^n) ∈ A)
    {Z : Field 2 → ℝ} (hZ : Measurable[info U] Z) (h : MemLp Z 2 μ.toMeasure) :
    moment μ Y Z ∈ A := by
  rw [← signal_toLp hY h]
  refine region hm (A.comap (signal hY).toLinearMap)
    (A.isClosed_of_finiteDimensional.preimage (signal hY).continuous) ?_ hZ h
  intro f n
  change signal hY _ ∈ A
  rw [signal_toLp]
  exact hp f n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
