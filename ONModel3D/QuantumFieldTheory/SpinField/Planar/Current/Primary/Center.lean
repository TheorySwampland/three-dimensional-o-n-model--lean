module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Pair

/-!
# Limits of the inverted pair

As the half-width tends to zero, the midpoint of the inverted pair tends
to the inverted center. Its direction tends to the reflected direction,
and its half-width tends to zero from above.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open Multiple
open Function Filter
open scoped Topology
open scoped Matrix
open Stress.Inversion (product center orient width product_pos product_zero continuous_product
  eventually_ne endpoint_plus endpoint_minus orient_unit)
open Stress.Geometry (radius_pos secant secant_zero reflection_orthogonal)

variable {y u : Point 2}


theorem center_tendsto (hy : y ≠ 0) (u : Point 2) :
    Tendsto (center y u) (𝓝 0) (𝓝 (inversion y)) := by
  have hr := (radius_pos hy).ne'
  have hp : product y u 0 ^ 2 ≠ 0 := by rw [product_zero]; positivity
  have hc : ContinuousAt (center y u) 0 := by
    unfold center
    have hd : Continuous fun h : ℝ => (radius y ^ 2 + h ^ 2) • y - (2 * h ^ 2 * (y ⬝ᵥ u)) • u := by
      fun_prop
    exact (((continuous_product y u).pow 2).continuousAt.inv₀ hp).smul hd.continuousAt
  have he : center y u 0 = inversion y := by
    funext i
    simp only [center, product_zero, inversion, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  rw [← he]
  exact hc

theorem orient_tendsto (hy : y ≠ 0) (u : Point 2) :
    Tendsto (orient y u) (𝓝 0) (𝓝 ((reflection y).mulVec u)) := by
  have hr := (radius_pos hy).ne'
  have hp : product y u 0 ≠ 0 := by rw [product_zero]; positivity
  have hc : ContinuousAt (orient y u) 0 := by
    unfold orient secant
    have hd : Continuous fun h : ℝ => (radius y ^ 2 + h ^ 2) • u - (2 * (y ⬝ᵥ u)) • y := by
      fun_prop
    exact ((continuous_product y u).continuousAt.inv₀ hp).smul hd.continuousAt
  have he : orient y u 0 = (reflection y).mulVec u := by
    rw [orient, product_zero, secant_zero hy, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hr),
      one_smul]
    rfl
  rw [← he]
  exact hc

theorem width_tendsto (hy : y ≠ 0) (u : Point 2) :
    Tendsto (width y u) (𝓝[>] 0) (𝓝[>] 0) := by
  have hr := radius_pos hy
  have hp : Tendsto (product y u) (𝓝[>] 0) (𝓝 (radius y ^ 2)) := by
    rw [← product_zero y u]
    exact ((continuous_product y u).tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h := (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))).div hp
      (pow_ne_zero 2 hr.ne')
    rw [zero_div] at h
    exact h
  · filter_upwards [self_mem_nhdsWithin, eventually_ne hy u] with t ht hn
    exact div_pos ht (product_pos hn.1 hn.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary
end
