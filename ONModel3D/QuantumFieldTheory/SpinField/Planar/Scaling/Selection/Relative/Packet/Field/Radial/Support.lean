module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Support.Integral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith

/-! The translated record is read by compact windows from a single cell.
Finite cylinders give membership in the moment space, and its closedness
retains every bounded Borel reading of the whole subcell record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial

open Uniqueness.Rank.Radial.Wall.Read (gain)
open Critical Critical.Interaction MeasureTheory Filter QFTInfra.Foundation Stress
open Equator.Rigid (normalizedLaw)
open Reference Recovery.Smooth.Exterior
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Topology

variable {Q : FieldLaw 2} {Δ a : ℝ} {f : Field 2 → ℝ}

open FirstZero (RegularLaw)
open Stress.Shear.Net (localSpace)
open Planar.Recovery.Strong.Magnetic (info info_le)
open Planar.Recovery.Strong.Exterior (Cylinder)
open Thermal.Bond (probe)

private theorem recorded (Q : FieldLaw 2) (c : Spacing)
    (hf : Measurable[information (core a)] f) (i : Site) :
    Measurable[info (Metric.closedBall (embed i) a)] (lift Q c i f) := by
  suffices ht : @Measurable (Field 2) (Field 2)
      (info (Metric.closedBall (embed i) a)) (information (core a))
      (fun ω => ((c.val / gain Q) • ω).comp (Reference.translate i)) from hf.comp ht
  unfold information
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info (Metric.closedBall (embed i) a)
  refine Measurable.of_eval fun g => ?_
  have hs : tsupport ⇑(Reference.translate i g.val) ⊆ Metric.closedBall (embed i) a := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall,dist_eq_norm]
    by_contra hn
    apply hx
    change g.val (x-embed i) = 0
    exact g.property _ hn
  have hc : HasCompactSupport ⇑(Reference.translate i g.val) :=
    (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) hs
  exact measurable_const.mul (Planar.Recovery.Strong.Magnetic.evaluate hc hs)

private theorem finite_support (hreg : RegularLaw Q) (ha : a < 1/2) (i : Site)
    {F : Thermal.Bond.Test} (hf : Cylinder (Metric.closedBall (embed i) a) F) :
    probe Q F ∈ localSpace Q (embed i) 2 := by
  obtain ⟨I,P,hP⟩ := hf
  let g (k : ↥I) := k.val.val
  have hi (k : ↥I) : Stress.Shear.Net.Inside (embed i) 2 (g k) := by
    refine ⟨k.val.property.1,fun y hy => ?_⟩
    have ht := Metric.mem_closedBall.mp (k.val.property.2 hy)
    rw [dist_eq_norm] at ht
    exact (Collision.Ring.radius_le_two_norm _).trans_lt (by linarith only [ht,ha])
  let X := fun ω : Field 2 => P (fun k => ω (g k))
  have hx : MemLp X 2 Q.toMeasure := by
    refine MemLp.of_bound ((P.continuous.comp (continuous_pi fun k =>
      continuous_eval_const (g k))).aestronglyMeasurable) ‖P‖ ?_
    exact .of_forall fun _ => P.norm_coe_le_norm _
  rw [show probe Q F = hx.toLp X from Lp.ext
    ((BoundedContinuousFunction.coeFn_toLp 2 Q.toMeasure ℝ F).trans
      ((EventuallyEq.of_eq hP).trans hx.coeFn_toLp.symm))]
  exact Stress.Shear.Net.Law.local_mem hreg hi P.continuous.measurable hx

theorem support (c : Spacing) (hreg : RegularLaw (normalizedLaw Q)) (ha : a < 1/2)
    (hf : Measurable[information (core a)] f) (hb : ∃ B, ∀ ω, |f ω| ≤ B) (i : Site) :
    ∃ h : MemLp (lift Q c i f) 2 (normalizedLaw Q).toMeasure,
      h.toLp _ ∈ localSpace (normalizedLaw Q) (embed i) 2 := by
  obtain ⟨B,hB⟩ := hb
  have hl : MemLp (lift Q c i f) 2 (normalizedLaw Q).toMeasure := by
    refine MemLp.of_bound (lift_measurable Q c hf i).aestronglyMeasurable B ?_
    exact .of_forall fun ω => (Real.norm_eq_abs _).trans_le (hB _)
  refine ⟨hl,?_⟩
  have hv : AEStronglyMeasurable[info (Metric.closedBall (embed i) a)]
      (hl.toLp _) (normalizedLaw Q).toMeasure :=
    (recorded Q c hf i).stronglyMeasurable.aestronglyMeasurable.congr hl.coeFn_toLp.symm
  apply (Submodule.isClosed_topologicalClosure _).closure_eq.subset
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨F,hF,hd⟩ := Uniqueness.Rank.Radial.Wall.approximate hv hε
  exact ⟨_,finite_support hreg ha i hF,hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial
