module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Euler.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Exponential
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! The exponential moment controls compact sets of the common
complex source. Dominated convergence on the product filter gives
local uniform convergence of the integrated Euler products. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Collision Filter MeasureTheory
open scoped Topology ComplexConjugate

variable {μ : FieldLaw 2} {A : Source}

theorem continuous_generator (hm : RegularLaw μ) (ha : Valid A) :
    Continuous (generator μ A) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hc : Continuous (amplitude A) :=
    (continuous_magnetic (A 0)).add (Complex.continuous_conj.comp (continuous_magnetic (A 1)))
  unfold generator
  refine continuousAt_of_dominated
    (.of_forall fun t => (continuous_const.mul hc).cexp.aestronglyMeasurable)
    ?_ (exp_integrable hm ha (‖z‖ + 1))
    (.of_forall fun ω => (continuous_id.mul continuous_const).cexp.continuousAt)
  filter_upwards [(continuous_norm.tendsto z).eventually_le_const (lt_add_one _)] with t ht
  refine .of_forall fun ω => (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul]
  refine mul_le_mul ht ?_ (norm_nonneg _) (by positivity)
  exact (norm_add_le _ _).trans_eq (by rw [Complex.norm_conj])

private theorem finite_joint (hm : RegularLaw μ) (ha : Valid A) (z : ℂ) :
    Tendsto (fun p : ℕ × ℂ => finite μ A p.1 p.2) (atTop ×ˢ 𝓝 z)
      (𝓝 (generator μ A z)) := by
  unfold finite generator
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun p => ?_) ?_ (exp_integrable hm ha (‖z‖ + 1))
    (.of_forall fun ω => euler_tendsto z _ _)
  · exact (((continuous_const.add (continuous_const.mul (continuous_magnetic (A 0)))).pow _).mul
      ((continuous_const.add (continuous_const.mul
        (Complex.continuous_conj.comp (continuous_magnetic (A 1))))).pow _)).aestronglyMeasurable
  · have hz : Tendsto (fun p : ℕ × ℂ => p.2) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
    filter_upwards [hz.norm.eventually_le_const (lt_add_one _)] with p hp
    exact .of_forall fun ω => euler_bound p.1 _ _ hp

theorem finite_tendsto (hm : RegularLaw μ) (ha : Valid A) :
    TendstoLocallyUniformly (finite μ A) (generator μ A) atTop :=
  tendstoLocallyUniformly_iff_forall_tendsto.mpr fun z =>
    ((((continuous_generator hm ha).tendsto z).comp tendsto_snd).prodMk_nhds
      (finite_joint hm ha z)).mono_right (nhds_le_uniformity _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
