module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Density

/-! Closed linear relations on compact powers pass to the original exterior information. -/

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
variable (H : Submodule ℝ (Magnetic μ)) (hc : IsClosed (H : Set (Magnetic μ)))
    (hp : ∀ (f : Window U) (n : ℕ), (memLp_power hm.products f.val n).toLp _ ∈ H)

include hc hp

theorem cylinder {Y : Thermal.Bond.Test} (hY : Cylinder U Y) : probe μ Y ∈ H := by
  obtain ⟨s,G,he⟩ := hY
  let f := fun j : ↥s => j.val
  have h := BoundedContinuousFunction.coeFn_toLp 2 μ.toMeasure ℝ Y
  have hf : (probe μ Y : Field 2 → ℝ) =ᵐ[μ.toMeasure]
      fun ω => G (fun j => ω (f j).val) := h.trans (EventuallyEq.of_eq he)
  have hx := (Lp.memLp (probe μ Y)).ae_eq hf
  have hz : probe μ Y = hx.toLp _ := Lp.ext (hf.trans hx.coeFn_toLp.symm)
  rw [hz]
  exact relation hm H hc hp f G.continuous.measurable hx

theorem region {Z : Field 2 → ℝ} (hZ : Measurable[info U] Z)
    (h : MemLp Z 2 μ.toMeasure) : h.toLp _ ∈ H := by
  have h₀ : AEStronglyMeasurable[info U] (h.toLp Z) μ.toMeasure :=
    hZ.stronglyMeasurable.aestronglyMeasurable.congr h.coeFn_toLp.symm
  apply hc.closure_eq.subset
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨Y,hY,hd⟩ := Uniqueness.Rank.Radial.Wall.approximate h₀ hε
  exact ⟨_,cylinder hm H hc hp hY,hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
