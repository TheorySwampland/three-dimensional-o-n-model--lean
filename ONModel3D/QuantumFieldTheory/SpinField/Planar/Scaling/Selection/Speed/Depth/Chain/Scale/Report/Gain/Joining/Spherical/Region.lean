module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Support.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Compact

/-! The polynomial span contains every square-integrable reading
of a closed region, including the full exterior of a ball. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical Critical.Interaction MeasureTheory Filter QFTInfra.Foundation Stress
open scoped Topology

variable {Q : FieldLaw 2} {G : Reference.Source} {U : Set (Point 2)} {f : Field 2 → ℝ}

open Reference (Generates)
open Current.Lattice.Unique (regionSpace)
open Planar.Recovery.Smooth.Exterior (information)
open Planar.Recovery.Strong.Magnetic (info)
open Planar.Recovery.Strong.Exterior (Cylinder)
open Thermal.Bond (probe)

private theorem supported_test (hreg : Generates G Q)
    {F : Thermal.Bond.Test} (hf : Cylinder U F) :
    probe Q F ∈ regionSpace (products hreg) U := by
  obtain ⟨I,P,hP⟩ := hf
  let g (k : ↥I) := k.val.val
  have hi (k : ↥I) : HasCompactSupport ⇑(g k) ∧ tsupport ⇑(g k) ⊆ U := k.val.property
  let X := fun ω : Field 2 => P (fun k => ω (g k))
  have hx : MemLp X 2 Q.toMeasure := by
    refine MemLp.of_bound ((P.continuous.comp (continuous_pi fun k =>
      continuous_eval_const (g k))).aestronglyMeasurable) ‖P‖ ?_
    exact .of_forall fun _ => P.norm_coe_le_norm _
  rw [show probe Q F = hx.toLp X from Lp.ext
    ((BoundedContinuousFunction.coeFn_toLp 2 Q.toMeasure ℝ F).trans
      ((EventuallyEq.of_eq hP).trans hx.coeFn_toLp.symm))]
  exact Spherical.cylinder hreg hi P.continuous.measurable hx

theorem support_ae (hreg : Generates G Q)
    {v : Thermal.Bond.Magnetic Q} (hv : AEStronglyMeasurable[info U] v Q.toMeasure) :
    v ∈ regionSpace (products hreg) U := by
  apply (Submodule.isClosed_topologicalClosure _).closure_eq.subset
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨F,hF,hd⟩ := Uniqueness.Rank.Radial.Wall.approximate hv hε
  exact ⟨_,supported_test hreg hF,hd⟩

theorem support_lp (hreg : Generates G Q)
    (h : MemLp f 2 Q.toMeasure) (hv : Measurable[info U] f) :
    h.toLp f ∈ regionSpace (products hreg) U :=
  support_ae hreg (hv.stronglyMeasurable.aestronglyMeasurable.congr h.coeFn_toLp.symm)

theorem compact (hU : IsClosed U) : information U ≤ info U := by
  rw [Planar.Recovery.Smooth.Exterior.Ball.compact_information]
  let _ : MeasurableSpace (Field 2) := info U
  apply Measurable.comap_le
  refine Measurable.of_eval fun f => Planar.Recovery.Strong.Magnetic.evaluate f.property.1 ?_
  exact closure_minimal (fun x hx => Classical.byContradiction fun he =>
    hx (f.property.2 x he)) hU

theorem region (hreg : Generates G Q) (hU : IsClosed U)
    (h : MemLp f 2 Q.toMeasure) (hv : Measurable[information U] f) :
    h.toLp f ∈ regionSpace (products hreg) U :=
  support_lp hreg h (hv.mono (compact hU) le_rfl)

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
