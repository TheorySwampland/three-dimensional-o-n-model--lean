module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Gap

/-! Measurable dependence of the spherical gap on a family of labelled configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Gap

variable {ι A : Type*} [Countable ι] [MeasurableSpace A]

theorem measurable_mass {z : A → ι → Space} {s : A → ι → ℝ} {u : A → ℝ}
    (hz : Measurable z) (hs : Measurable s) (hu : Measurable u) :
    Measurable (fun a => mass (z a) (s a) (u a)) := by
  let U : Set (A × Space) :=
    ⋃ i, {p | s p.1 i ≤ u p.1 ∧ dist p.2 (z p.1 i) < u p.1}
  have hU : MeasurableSet U := by
    refine MeasurableSet.iUnion fun i => ?_
    exact (measurableSet_le ((measurable_pi_apply i).comp (hs.comp measurable_fst))
      (hu.comp measurable_fst)).inter
      (measurableSet_lt (measurable_snd.dist ((measurable_pi_apply i).comp (hz.comp measurable_fst))) (hu.comp measurable_fst))
  have he (a : A) : Prod.mk a ⁻¹' U = cover (z a) (s a) (u a) := by
    ext x
    simp only [U,cover,mem_preimage,mem_iUnion,mem_ofPred_eq,mem_ball]
  simpa only [he,mass,measureReal_def] using
    (measurable_measure_prodMk_left (ν := area) hU).ennreal_toReal

/-- Joint measurability follows by taking measurable sections twice. -/
theorem measurable_total {z : A → ι → Space} {s : A → ι → ℝ} {D : A → ℝ}
    (hz : Measurable z) (hs : Measurable s) (hD : Measurable D) :
    Measurable (fun a => total (z a) (s a) (D a)) := by
  let U : Set (A × ℝ) := {p | p.2 ∈ Ioc 0 (D p.1)}
  have hU : MeasurableSet U := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (hD.comp measurable_fst))
  let f (p : A × ℝ) := density (z p.1) (s p.1) p.2
  have hf : Measurable f :=
    (measurable_mass (hz.comp measurable_fst) (hs.comp measurable_fst) measurable_snd).div
      (measurable_snd.pow_const 4)
  have hi : Measurable (fun a => ∫ u, U.indicator f (a,u)) :=
    (hf.indicator hU).stronglyMeasurable.integral_prod_right'.measurable
  convert hi using 1
  funext a
  rw [total,← integral_indicator measurableSet_Ioc]
  rfl

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
