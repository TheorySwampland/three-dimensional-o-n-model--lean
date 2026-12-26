module

public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Patch
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! Scaling the fixed angular chart to width L. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart

open MeasureTheory Set Filter Rotor
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+}

open Direction FixedCenter.Large.Radial

def scale (L : ℕ+) (a : Field N) : Field N := (Real.sqrt L.val)⁻¹ • a

def region (N L : ℕ+) (t : ℝ) := Metric.ball (0 : Field N) (t * Real.sqrt L.val)

theorem sqrt_pos (L : ℕ+) : 0 < Real.sqrt L.val := Real.sqrt_pos.mpr (by exact_mod_cast L.pos)

theorem point_scale (L : ℕ+) (a : Field N) : point 1 (scale L a) = point L a := by
  simp [point, turn, scale, div_eq_mul_inv, mul_comm]

theorem continuous_scale (N L : ℕ+) : Continuous (scale (N := N) L) :=
  (continuous_id (X := Field N)).const_smul (Real.sqrt L.val)⁻¹

theorem scale_injective (N L : ℕ+) : Function.Injective (scale (N := N) L) :=
  fun _ _ h => (smul_right_inj (inv_pos.mpr (sqrt_pos L)).ne').mp h

theorem norm_scale (L : ℕ+) (a : Field N) : ‖scale L a‖ = ‖a‖ / Real.sqrt L.val := by
  rw [scale, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (sqrt_pos L)).le, div_eq_inv_mul]

theorem scale_mem {t : ℝ} {a : Field N} :
    scale L a ∈ Metric.ball 0 t ↔ a ∈ region N L t := by
  simp only [region, Metric.mem_ball, dist_zero_right, norm_scale, div_lt_iff₀ (sqrt_pos L)]

theorem scale_region (N L : ℕ+) (t : ℝ) :
    scale L '' region N L t = Metric.ball 0 t := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ h => scale_mem.mpr h) ?_
  intro b hb
  have he : scale L (Real.sqrt L.val • b) = b := inv_smul_smul₀ (sqrt_pos L).ne' _
  exact ⟨_, scale_mem.mp (by rwa [he]), he⟩

theorem point_image (L : ℕ+) (A : Set (Field N)) :
    point L '' A = point 1 '' (scale L '' A) := by
  rw [image_image]
  exact image_congr fun a _ => (point_scale L a).symm

theorem image_region (N L : ℕ+) (t : ℝ) :
    point L '' region N L t = point 1 '' Metric.ball (0 : Field N) t := by
  rw [point_image, scale_region]

theorem integral_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℕ+) (A : Set (Field N)) (F : Field N → E) :
    (Real.sqrt L.val) ^ (N.val - 1) • (∫ u in scale L '' A, F u) =
      ∫ a in A, F (scale L a) := by
  have h := Measure.setIntegral_comp_smul_of_pos volume F A (inv_pos.mpr (sqrt_pos L))
  rw [finrank_field, inv_pow, inv_inv] at h
  exact h.symm

variable {t : ℝ}

theorem Patch.injOn (h : Patch N t) (L : ℕ+) : InjOn (point L) (region N L t) := by
  intro a ha b hb he
  apply scale_injective N L
  apply h.injective (scale_mem.mpr ha) (scale_mem.mpr hb)
  rw [projected, projected, point_scale, point_scale, he]

theorem Patch.measurable_image (h : Patch N t) {A : Set (Field N)}
    (hA : MeasurableSet A) (ha : A ⊆ region N L t) :
    MeasurableSet (point L '' A) :=
  hA.image_of_continuousOn_injOn (continuous_point N L).continuousOn ((h.injOn L).mono ha)

theorem Patch.integral (h : Patch N t) {A : Set (Field N)} (hA : MeasurableSet A)
    (ha : A ⊆ region N L t) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Spin N → E) :
    (area N * (Real.sqrt L.val) ^ (N.val - 1)) • (∫ s in point L '' A, F s ∂sphereLaw N) =
      ∫ a in A, weight (scale L a) • F (point L a) := by
  have hb : scale L '' A ⊆ Metric.ball 0 t :=
    image_subset_iff.mpr fun a h' => scale_mem.mpr (ha h')
  have hm := ((continuous_scale N L).measurableEmbedding (scale_injective N L)).measurableSet_image' hA
  rw [mul_comm, mul_smul, point_image, integral_point hm (h.half.mono_left hb)
    (h.injective.mono hb), integral_scale]
  simp only [point_scale]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart
end
