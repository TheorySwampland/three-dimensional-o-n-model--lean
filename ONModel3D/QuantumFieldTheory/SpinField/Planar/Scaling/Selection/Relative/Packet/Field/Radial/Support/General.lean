module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Transfer

/-! Square-integrable readings of a region inside a magnetic ball.
Compact windows keep the strict radius bound on the support of each
approximant, even if the region accumulates on the boundary. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial

open Critical Critical.Interaction MeasureTheory Filter QFTInfra.Foundation Stress
open scoped Topology

variable {Q : FieldLaw 2} {x : Point 2} {r : ℝ} {U : Set (Point 2)} {f : Field 2 → ℝ}

open FirstZero (RegularLaw)
open Stress.Shear.Net (localSpace)
open Planar.Recovery.Strong.Magnetic (info)
open Planar.Recovery.Strong.Exterior (Cylinder)
open Thermal.Bond (probe)

private theorem supported_test (hreg : RegularLaw Q)
    (hU : ∀ y ∈ U, Critical.Interaction.radius (y-x) < r)
    {F : Thermal.Bond.Test} (hf : Cylinder U F) :
    probe Q F ∈ localSpace Q x r := by
  obtain ⟨I,P,hP⟩ := hf
  let g (k : ↥I) := k.val.val
  have hi (k : ↥I) : Stress.Shear.Net.Inside x r (g k) :=
    ⟨k.val.property.1,fun y hy => hU y (k.val.property.2 hy)⟩
  let X := fun ω : Field 2 => P (fun k => ω (g k))
  have hx : MemLp X 2 Q.toMeasure := by
    refine MemLp.of_bound ((P.continuous.comp (continuous_pi fun k =>
      continuous_eval_const (g k))).aestronglyMeasurable) ‖P‖ ?_
    exact .of_forall fun _ => P.norm_coe_le_norm _
  rw [show probe Q F = hx.toLp X from Lp.ext
    ((BoundedContinuousFunction.coeFn_toLp 2 Q.toMeasure ℝ F).trans
      ((EventuallyEq.of_eq hP).trans hx.coeFn_toLp.symm))]
  exact Stress.Shear.Net.Law.local_mem hreg hi P.continuous.measurable hx

theorem support_ae (hreg : RegularLaw Q) (hU : ∀ y ∈ U, Critical.Interaction.radius (y-x) < r)
    {v : Thermal.Bond.Magnetic Q} (hv : AEStronglyMeasurable[info U] v Q.toMeasure) :
    v ∈ localSpace Q x r := by
  apply (Submodule.isClosed_topologicalClosure _).closure_eq.subset
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨F,hF,hd⟩ := Uniqueness.Rank.Radial.Wall.approximate hv hε
  exact ⟨_,supported_test hreg hU hF,hd⟩

theorem support_lp (hreg : RegularLaw Q) (hU : ∀ y ∈ U, Critical.Interaction.radius (y-x) < r)
    (h : MemLp f 2 Q.toMeasure) (hv : Measurable[info U] f) :
    h.toLp f ∈ localSpace Q x r :=
  support_ae hreg hU (hv.stronglyMeasurable.aestronglyMeasurable.congr h.coeFn_toLp.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial
