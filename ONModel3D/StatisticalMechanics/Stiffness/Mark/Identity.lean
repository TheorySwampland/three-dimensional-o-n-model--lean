module

public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Source
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Bias

/-! The means of both marked kernels and of the marked readings,
continuity/scalar-variance/transport.md, (1) and (4), and the order of means of
functions of the components and the angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark

open Function MeasureTheory Set
open LeeYang (prior mean partition)
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {H : V → SpinSpace N}
  {h : V → ℝ} {α : ℝ} {y : SpinSpace N}

namespace Axes

variable (E : Axes N)

theorem chartMean_kernel₁ (i j : V) : E.chartMean J H (fun u t _ _ => E.kernel₁ J H u t i j) =
    mean (spinAction J H) (axisKernel J H E.p i j) := by
  rw [← E.chartMean_sample (continuous_axisKernel i j)]
  congr 1
  funext u t s z
  rw [axisKernel, along_p_sample, kernel_signed, kernel₁]

theorem chartMean_kernel₂ (i j : V) : E.chartMean J H (fun u t _ _ => E.kernel₂ J H u t i j) =
    mean (spinAction J H) (axisKernel J H E.q i j) := by
  rw [← E.chartMean_sample (continuous_axisKernel i j)]
  congr 1
  funext u t s z
  rw [axisKernel, along_q_sample, kernel_signed, kernel₂]

/-- Both kernels have the mean of the open paths of the graph, for all fields. -/
theorem mean_kernel₁_open (i j : V) :
    E.chartMean J H (fun u t _ _ => E.kernel₁ J H u t i j) = openKernel J H i j := by
  rw [chartMean_kernel₁, mean_axisKernel_open E.two_le E.norm_p]

theorem mean_kernel₂_open (i j : V) :
    E.chartMean J H (fun u t _ _ => E.kernel₂ J H u t i j) = openKernel J H i j := by
  rw [chartMean_kernel₂, mean_axisKernel_open E.two_le E.norm_q]

/-- The mean of the first kernel is the two-point function of an empty axis. -/
theorem mean_kernel₁ (hJ : ∀ x y, J x y = J y x) (hy : ‖y‖ = 1) (hH : ∀ i, ⟪H i, y⟫_ℝ = 0)
    (i j : V) : E.chartMean J H (fun u t _ _ => E.kernel₁ J H u t i j) =
      mean (spinAction J H) fun σ => along y (vectors σ) i * along y (vectors σ) j := by
  rw [chartMean_kernel₁, mean_axisKernel E.two_le hJ E.norm_p hy hH]

/-- The mean of the second kernel is the same two-point function. -/
theorem mean_kernel₂ (hJ : ∀ x y, J x y = J y x) (hy : ‖y‖ = 1) (hH : ∀ i, ⟪H i, y⟫_ℝ = 0)
    (i j : V) : E.chartMean J H (fun u t _ _ => E.kernel₂ J H u t i j) =
      mean (spinAction J H) fun σ => along y (vectors σ) i * along y (vectors σ) j := by
  rw [chartMean_kernel₂, mean_axisKernel E.two_le hJ E.norm_q hy hH]

/-- The mean of the marked reading of any array. -/
theorem mean_reading₁ (hJ : ∀ x y, J x y = J y x) (hy : ‖y‖ = 1) (hH : ∀ i, ⟪H i, y⟫_ℝ = 0)
    (d : V → ℝ) (i : V) :
    E.chartMean J H (fun u t _ _ => first (E.radii u) t i * E.reading₁ J H d u t i) =
      ∑ j, d j * mean (spinAction J H) fun σ =>
        along y (vectors σ) i * along y (vectors σ) j := by
  have hc (j : V) : Continuous fun σ => d j * axisKernel J H E.p i j σ :=
    continuous_const.mul (continuous_axisKernel i j)
  have h1 : E.chartMean J H (fun u t _ _ => first (E.radii u) t i * E.reading₁ J H d u t i) =
      mean (spinAction J H) fun σ => ∑ j, d j * axisKernel J H E.p i j σ := by
    rw [← E.chartMean_sample (continuous_finsetSum _ fun j _ => hc j)]
    congr 1
    funext u t s z
    simp only [axisKernel, along_p_sample, kernel_signed]
    rw [reading₁, ← sum_kernel]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h1, FixedCenter.Large.Window.mean_sum continuous_spinAction Finset.univ
    (fun j σ => d j * axisKernel J H E.p i j σ) hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LayerBridge.Capacity.mean_const_mul, mean_axisKernel E.two_le hJ E.norm_p hy hH]

/-- The mean of the marked reading of any array on the second axis. -/
theorem mean_reading₂ (hJ : ∀ x y, J x y = J y x) (hy : ‖y‖ = 1) (hH : ∀ i, ⟪H i, y⟫_ℝ = 0)
    (d : V → ℝ) (i : V) :
    E.chartMean J H (fun u t _ _ => second (E.radii u) t i * E.reading₂ J H d u t i) =
      ∑ j, d j * mean (spinAction J H) fun σ =>
        along y (vectors σ) i * along y (vectors σ) j := by
  have hc (j : V) : Continuous fun σ => d j * axisKernel J H E.q i j σ :=
    continuous_const.mul (continuous_axisKernel i j)
  have h1 : E.chartMean J H (fun u t _ _ => second (E.radii u) t i * E.reading₂ J H d u t i) =
      mean (spinAction J H) fun σ => ∑ j, d j * axisKernel J H E.q i j σ := by
    rw [← E.chartMean_sample (continuous_finsetSum _ fun j _ => hc j)]
    congr 1
    funext u t s z
    simp only [axisKernel, along_q_sample, kernel_signed]
    rw [reading₂, ← sum_kernel]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h1, FixedCenter.Large.Window.mean_sum continuous_spinAction Finset.univ
    (fun j σ => d j * axisKernel J H E.q i j σ) hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LayerBridge.Capacity.mean_const_mul, mean_axisKernel E.two_le hJ E.norm_q hy hH]

/-- The identity (4). -/
theorem mean_source (hJ : ∀ x y, J x y = J y x) (hH : E.Parallel H h α) (f : V → ℝ) (i : V) :
    E.chartMean J H (fun u t _ _ => first (E.radii u) t i *
        E.reading₁ J H (fun j => along E.p H j * f j) u t i) =
      Real.cos α * ∑ j, h j * f j * mean (spinAction J H) fun σ =>
        along (E.tilt α) (vectors σ) i * along (E.tilt α) (vectors σ) j := by
  rw [E.mean_reading₁ hJ (E.norm_tilt α) hH.orthogonal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [(hH j).1]; ring

omit [Fintype V] [DecidableEq V] in
theorem continuous_radii : Continuous (E.radii (V := V)) :=
  continuous_pi fun i => E.continuous_radius.comp
    (continuous_subtypeVal.comp (continuous_apply i))

omit [Fintype V] [DecidableEq V] in
theorem continuous_first_radii :
    Continuous fun x : (V → Spin N) × (V → ℝ) => first (E.radii x.1) x.2 :=
  continuous_pi fun i => ((continuous_apply i).comp (E.continuous_radii.comp continuous_fst)).mul
    (Real.continuous_cos.comp ((continuous_apply i).comp continuous_snd))

omit [Fintype V] [DecidableEq V] in
theorem continuous_second_radii :
    Continuous fun x : (V → Spin N) × (V → ℝ) => second (E.radii x.1) x.2 :=
  continuous_pi fun i => ((continuous_apply i).comp (E.continuous_radii.comp continuous_fst)).mul
    (Real.continuous_sin.comp ((continuous_apply i).comp continuous_snd))

theorem continuous_reading₁ (d : V → ℝ) (i : V) :
    Continuous fun x : (V → Spin N) × (V → ℝ) => E.reading₁ J H d x.1 x.2 i :=
  (continuous_reading i).comp E.continuous_first_radii

theorem continuous_reading₂ (d : V → ℝ) (i : V) :
    Continuous fun x : (V → Spin N) × (V → ℝ) => E.reading₂ J H d x.1 x.2 i :=
  (continuous_reading i).comp E.continuous_second_radii

omit [DecidableEq V] in
theorem integrable_chart {G : (V → Spin N) × (V → ℝ) → ℝ} (hG : Continuous G) :
    Integrable G ((prior V N).prod (angles V)) := by
  obtain ⟨C, hC⟩ := ((isCompact_univ (X := V → Spin N)).prod
    (isCompact_quadrant (V := V))).exists_bound_of_continuousOn hG.continuousOn
  refine Integrable.of_bound hG.aestronglyMeasurable C ?_
  have h := (Measure.quasiMeasurePreserving_snd (μ := prior V N) (ν := angles V)).ae
    (ae_quadrant (V := V))
  filter_upwards [h] with x hx
  exact hC x ⟨trivial, hx⟩

theorem continuous_chartWeight : Continuous fun x : (V → Spin N) × (V → ℝ) => E.outer J H x.1 *
    angleWeight J (along E.p H) (along E.q H) (E.radii x.1) x.2 :=
  (E.continuous_outer.comp continuous_fst).mul
    ((continuous_mass.comp E.continuous_first_radii).mul
      (continuous_mass.comp E.continuous_second_radii))

/-- Compare two means through their angular integrals. -/
theorem chartMean_le {F G : (V → Spin N) → (V → ℝ) → ℝ}
    (hF : Continuous fun x : (V → Spin N) × (V → ℝ) => F x.1 x.2)
    (hG : Continuous fun x : (V → Spin N) × (V → ℝ) => G x.1 x.2)
    (hFG : ∀ u, ∫ t, F u t * angleWeight J (along E.p H) (along E.q H) (E.radii u) t ∂angles V ≤
      ∫ t, G u t * angleWeight J (along E.p H) (along E.q H) (E.radii u) t ∂angles V) :
    E.chartMean J H (fun u t _ _ => F u t) ≤ E.chartMean J H fun u t _ _ => G u t := by
  have hi {F : (V → Spin N) → (V → ℝ) → ℝ}
      (hF : Continuous fun x : (V → Spin N) × (V → ℝ) => F x.1 x.2) :
      Integrable (fun u => E.outer J H u * ∫ t, F u t *
        angleWeight J (along E.p H) (along E.q H) (E.radii u) t ∂angles V) (prior V N) := by
    have h1 := (integrable_chart
      (hF.mul (E.continuous_chartWeight (J := J) (H := H)))).integral_prod_left
    refine h1.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => mul_left_comm _ _ _)
  rw [chartMean_angle, chartMean_angle]
  refine div_le_div_of_nonneg_right (integral_mono (hi hF) (hi hG) fun u => ?_)
    (LeeYang.partition_pos continuous_spinAction).le
  exact mul_le_mul_of_nonneg_left (hFG u) (E.outer_pos u).le

theorem chartMean_mono {F G : (V → Spin N) → (V → ℝ) → ℝ}
    (hF : Continuous fun x : (V → Spin N) × (V → ℝ) => F x.1 x.2)
    (hG : Continuous fun x : (V → Spin N) × (V → ℝ) => G x.1 x.2)
    (hFG : ∀ u, ∀ t ∈ quadrant V, F u t ≤ G u t) :
    E.chartMean J H (fun u t _ _ => F u t) ≤ E.chartMean J H fun u t _ _ => G u t := by
  refine E.chartMean_le hF hG fun u => ?_
  have hu : Continuous fun t : V → ℝ => (u, t) := continuous_const.prodMk continuous_id
  refine integral_mono_ae (integrable_angles ((hF.comp hu).mul continuous_angleWeight).continuousOn)
    (integrable_angles ((hG.comp hu).mul continuous_angleWeight).continuousOn) ?_
  filter_upwards [ae_quadrant (V := V)] with t ht
  exact mul_le_mul_of_nonneg_right (hFG u t ht) (angleWeight_pos t).le

theorem chartMean_const_mul (c : ℝ) (F : (V → Spin N) → (V → ℝ) → ℝ) :
    E.chartMean J H (fun u t _ _ => c * F u t) = c * E.chartMean J H fun u t _ _ => F u t := by
  rw [chartMean_angle, chartMean_angle, ← mul_div_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [mul_assoc c, integral_const_mul]
  ring

theorem chartMean_nonneg {F : (V → Spin N) → (V → ℝ) → ℝ}
    (hF : Continuous fun x : (V → Spin N) × (V → ℝ) => F x.1 x.2)
    (h : ∀ u, ∀ t ∈ quadrant V, 0 ≤ F u t) : 0 ≤ E.chartMean J H fun u t _ _ => F u t := by
  have h1 := E.chartMean_mono (J := J) (H := H) (F := fun _ _ => 0) continuous_const hF h
  have h2 := E.chartMean_const_mul (J := J) (H := H) 0 fun _ _ => 0
  simp only [mul_zero, zero_mul] at h2
  rwa [h2] at h1

end Axes

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark
end
