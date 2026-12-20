module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Free
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.UniqueSpin

/-! The left limit of the planar free susceptibility, os/vector/endpoint.md,
lines 15 and 164–172. A single fixed box suffices for each lower bound. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open Filter
open scoped Topology

theorem tendsto_free_susceptibility {β : ℝ} (hb : 0 < β)
    (hs : ¬ Summable (spinTwoPoint (XY.freeState β)))
    (hbelow : ∀ b : ℝ, 0 < b → b < β → Summable (spinTwoPoint (XY.freeState b))) :
    Tendsto (fun b => ∑' x, spinTwoPoint (XY.freeState b) x) (𝓝[<] β) atTop := by
  refine tendsto_atTop.mpr fun C => ?_
  have hp := XY.Current.spinState_twoPoint_nonneg .blue hb.le
  obtain ⟨r, hr⟩ := ((local_unbounded hp hs).eventually_gt_atTop C).exists
  have ht := (XY.leftContinuous_freeState hb).mono_left (nhdsWithin_mono β Set.Iio_subset_Iic_self)
  have h := ((continuous_local 2 r).tendsto _).comp ht
  filter_upwards [h.eventually_const_lt hr, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hb)] with b hC hlt hpos
  exact hC.le.trans ((hbelow b hpos hlt).sum_le_tsum (box r)
    (fun x _ => XY.Current.spinState_twoPoint_nonneg .blue (le_of_lt hpos) x))

theorem tendsto_free_isotropic {β : ℝ} (hb : 0 < β) (hu : UniqueIsotropic 2 β) :
    Tendsto XY.freeState (𝓝[<] β) (𝓝 (isotropicState 2 β)) := by
  rw [← XY.freeState_eq_isotropic hb.le hu]
  exact (XY.leftContinuous_freeState hb).mono_left (nhdsWithin_mono β Set.Iio_subset_Iic_self)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
