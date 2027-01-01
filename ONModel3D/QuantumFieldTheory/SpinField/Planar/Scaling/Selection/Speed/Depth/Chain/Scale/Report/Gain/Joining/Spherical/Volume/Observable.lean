module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Protection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Measure

/-! Borel dependence of the physical units and the price of a mixed word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Network Network.Flow
open Atlas (Space)
open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Graph

variable {g : Graph} {B D A : ℝ}

abbrev Input (n : ℕ) := (Fin n → Item) × Poles n

variable {n : ℕ}

set_option maxHeartbeats 1000000 in
theorem measurable_point (i : Fin n) :
    Measurable (fun x : Input n => (assemble n x).point i) := by
  have hz : Measurable (fun x : Input n => (assemble n x).pole i) :=
    (measurable_pi_apply i).comp (measurable_subtypeVal.comp measurable_snd)
  have hu : Measurable (fun x : Input n => ((assemble n x).word.2 i).center) :=
    Item.measurable_center.comp ((measurable_pi_apply i).comp measurable_fst)
  simpa only [Function.comp_def,point] using Atlas.measurable_chart.comp (hz.prodMk hu)

theorem measurable_initial (i : Fin n) :
    Measurable (fun x : Input n => (assemble n x).initialScale i) := by
  have hi : Measurable (fun x : Input n => x.1 i) := (measurable_pi_apply i).comp measurable_fst
  exact (Atlas.unit_smooth.continuous.measurable.comp
    (Item.measurable_center.comp hi)).mul (Item.measurable_first.comp hi)

theorem measurable_final (B : ℝ) (i : Fin n) :
    Measurable (fun x : Input n => (assemble n x).finalScale B i) := by
  have hi : Measurable (fun x : Input n => x.1 i) := (measurable_pi_apply i).comp measurable_fst
  exact (Atlas.unit_smooth.continuous.measurable.comp
    (Item.measurable_center.comp hi)).mul ((Item.measurable_last B).comp hi)

theorem measurable_gap (s : ℝ) : Measurable (fun g : Graph => g.gap s) :=
  measurable fun _ => Atlas.Gap.measurable_total (measurable_pi_iff.mpr measurable_point)
    (measurable_pi_iff.mpr measurable_initial) measurable_const

theorem measurable_pred {P : Graph → Prop}
    (h : ∀ n, MeasurableSet {x : Input n | P (assemble n x)}) :
    MeasurableSet {g : Graph | P g} := by
  have hm : MeasurableSet {x : Code | P (code.symm x)} :=
    MeasurableSpace.measurableSet_iInf.mpr h
  simpa only [Set.preimage_ofPred_eq,Equiv.symm_apply_apply] using measurable_code hm

theorem measurable_clearance {f : Graph → Space} (hf : Measurable f) (D B : ℝ) :
    MeasurableSet {g : Graph | g.Clearance D B (f g)} := by
  apply measurable_pred
  intro n
  have he : {x : Input n | (assemble n x).Clearance D B (f (assemble n x))} =
      ⋂ i : Fin n, {x : Input n | D * (assemble n x).finalScale B i ≤
        dist ((assemble n x).point i) (-f (assemble n x))} := by
    ext
    simp only [mem_iInter]
    exact Iff.rfl
  rw [he]
  exact .iInter fun i => measurableSet_le ((measurable_final B i).const_mul _)
    ((measurable_point i).dist (hf.comp (measurable_assemble n)).neg)

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
