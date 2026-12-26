module

public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Area
import Mathlib.Tactic

/-! Surface measure on the hemisphere is the pushforward under central projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart

open MeasureTheory Set Filter Rotor
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+}

open FixedCenter.Large.Radial

theorem ray_embedding (N : ℕ+) : MeasurableEmbedding (ray (N := N)) :=
  (continuous_ray N).measurableEmbedding
    (show Function.LeftInverse ratio (ray (N := N)) from ratio_ray).injective

theorem restrict_image_ray {A : Set (Field N)} (ha : MeasurableSet A) :
    (volume : Measure (SpinSpace N)).toSphere.restrict (ray '' A) =
      ((volume.restrict A).withDensity
        (fun y => ENNReal.ofReal (height y ^ N.val))).map ray := by
  ext B hb
  have hm := (ray_embedding N).measurableSet_image' ha
  have hu : B ∩ ray '' A ⊆ upper N := by
    rintro _ ⟨_, y, _, rfl⟩
    show 0 < (ray y).val 0
    rw [ray_zero]
    exact height_pos y
  rw [Measure.restrict_apply hb, surface_apply (hb.inter hm) hu, preimage_inter,
    preimage_image_eq _ (ray_embedding N).injective, Measure.map_apply (ray_embedding N).measurable hb,
    withDensity_apply _ ((ray_embedding N).measurable hb),
    Measure.restrict_restrict ((ray_embedding N).measurable hb)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem area_integral (F : Spin N → E) (B : Set (Spin N)) :
    area N • (∫ x in B, F x ∂sphereLaw N) =
      ∫ x in B, F x ∂(volume : Measure (SpinSpace N)).toSphere := by
  rw [sphereLaw, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_inv]
  exact smul_inv_smul₀ area_pos.ne' _

theorem integral_ray {A : Set (Field N)} (ha : MeasurableSet A) (F : Spin N → E) :
    area N • (∫ s in ray '' A, F s ∂sphereLaw N) =
      ∫ y in A, height y ^ N.val • F (ray y) := by
  have hm : Measurable (fun y : Field N => ENNReal.ofReal (height y ^ N.val)) :=
    ((continuous_height N).pow _).measurable.ennreal_ofReal
  rw [area_integral, restrict_image_ray ha, (ray_embedding N).integral_map,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun y => by
    dsimp only; rw [ENNReal.toReal_ofReal (pow_nonneg (height_pos y).le _)])

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart
end
