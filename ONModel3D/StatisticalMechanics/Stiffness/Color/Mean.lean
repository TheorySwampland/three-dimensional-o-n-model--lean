module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Volume
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Identify
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The mean of the marked kernel in a selected state is the two-point function of
any axis orthogonal to the field, also without a field. No path is lost at
infinity. The conditional signs are positive states on every axis, so the box
kernels at the actual coordinates converge to the kernel on every axis, and
their means do not depend on the axis. On an axis orthogonal to the field the
conditional mean signs vanish, and there the kernel is the two-point function,
continuity/scalar-variance/potential.md, section 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Frozen (IsSelectedState)
open QuantumFieldTheory.SpinField.Critical.Replacement (tendsto_box)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β H : ℝ} {e u : Spin N} {Λ : Finset Site} {x y : Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The strength of the field along an axis. -/
abbrev along (e : Spin N) (H : ℝ) (p : SpinSpace N) : ℝ := H * ⟪e.val, p⟫_ℝ

theorem amplitude_nonneg (p : SpinSpace N) (σ : SpinConfiguration N) (x : Site) :
    0 ≤ amplitude p σ x := abs_nonneg _

theorem amplitude_mem (u : Spin N) (σ : SpinConfiguration N) (x : Site) :
    amplitude u.val σ x ∈ Set.Icc (0:ℝ) 1 := Frozen.amplitude_mem u σ x

theorem continuous_amplitude (p : SpinSpace N) : Continuous (amplitude (N := N) p) :=
  continuous_pi fun x => ((continuous_apply x).comp (continuous_coordinate p)).abs

theorem coordinate_paint (u : Spin N) (σ : SpinConfiguration N) (ω : Site → Bool) :
    coordinate u.val (Frozen.paint u σ ω) = tinted ω (amplitude u.val σ) :=
  funext fun x => (Frozen.height_paint u σ ω x).trans (mul_comm _ _)

theorem continuous_tinted (a : Site → ℝ) : Continuous fun ω : Site → Bool => tinted ω a :=
  continuous_pi fun x => (Frozen.continuous_sign x).mul continuous_const

theorem continuous_boxKernel_tinted (β s : ℝ) (Λ : Finset Site) (a : Site → ℝ) (x y : Site) :
    Continuous fun ω : Site → Bool => boxKernel β s Λ (tinted ω a) x y :=
  (continuous_boxKernel β Λ x y).comp (continuous_const.prodMk (continuous_tinted a))

/-- The box kernel, averaged over the exterior signs, lies between the box
kernel with positive signs and the kernel. -/
theorem boxKernel_le_integral {s : ℝ} {a : Site → ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (ha : ∀ x, 0 ≤ a x) (Λ : Finset Site) (x y : Site) :
    boxKernel β s Λ a x y ≤
      ∫ ω, boxKernel β s Λ (tinted ω a) x y ∂(Frozen.law β s a).toMeasure := by
  have h := integral_mono (μ := (Frozen.law β s a).toMeasure) (integrable_const _)
    (integrable_law β s a (continuous_boxKernel_tinted β s Λ a x y))
      fun ω => boxKernel_le_tinted hβ ha (abs_of_nonneg hs).le Λ ω x y
  rwa [integral_const, probReal_univ, one_smul] at h

theorem integral_boxKernel_le {s : ℝ} {a : Site → ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (ha : ∀ x, 0 ≤ a x) (Λ : Finset Site) (x y : Site) :
    ∫ ω, boxKernel β s Λ (tinted ω a) x y ∂(Frozen.law β s a).toMeasure ≤ kernel β s a x y := by
  by_cases hm : x ∈ Λ ∧ y ∈ Λ
  · refine le_of_tendsto (tendsto_plusBox hβ ha s (continuous_boxKernel_tinted β s Λ a x y)) ?_
    filter_upwards [eventually_ge_atTop Λ] with Ω h
    exact (plusBox_boxKernel_le hβ ha s h hm.1 hm.2).trans (boxKernel_le_kernel hβ hs ha Ω x y)
  · simp only [boxKernel_out β s _ hm, integral_zero]
    exact kernel_nonneg hβ hs ha x y

theorem amplitude_mul_le_one (u : Spin N) (σ : SpinConfiguration N) (x y : Site) :
    amplitude u.val σ x * amplitude u.val σ y ≤ 1 :=
  (mul_le_of_le_one_right (amplitude_nonneg _ _ _) (amplitude_mem u σ y).2).trans (amplitude_mem u σ x).2

theorem integrable_boxKernel (hβ : 0 ≤ β) {s : ℝ} (hs : 0 ≤ s) (u : Spin N) (Λ : Finset Site)
    (x y : Site) : Integrable (fun σ => boxKernel β s Λ (amplitude u.val σ) x y) ν.toMeasure := by
  refine Integrable.of_bound ((continuous_boxKernel β Λ x y).comp
    (continuous_const.prodMk (continuous_amplitude u.val))).aestronglyMeasurable 1
      (Eventually.of_forall fun σ => ?_)
  rw [Real.norm_of_nonneg (boxKernel_nonneg hβ s Λ _ x y)]
  exact (boxKernel_le_mul hβ hs (amplitude_nonneg _ σ) Λ x y).trans (amplitude_mul_le_one u σ x y)

theorem kernel_le_one (hβ : 0 ≤ β) {s : ℝ} (hs : 0 ≤ s) (u : Spin N) (σ : SpinConfiguration N)
    (x y : Site) : kernel β s (amplitude u.val σ) x y ≤ 1 :=
  (kernel_le_mul hβ hs (amplitude_nonneg _ σ) x y).trans (amplitude_mul_le_one u σ x y)

theorem integrable_kernel (hβ : 0 ≤ β) {s : ℝ} (hs : 0 ≤ s) (u : Spin N) (x y : Site) :
    Integrable (fun σ => kernel β s (amplitude u.val σ) x y) ν.toMeasure := by
  refine Integrable.of_bound (measurable_kernel hβ hs (fun σ => amplitude_nonneg u.val σ)
    (continuous_amplitude u.val).measurable x y).aestronglyMeasurable 1
      (Eventually.of_forall fun σ => ?_)
  rw [Real.norm_of_nonneg (kernel_nonneg hβ hs (amplitude_nonneg _ σ) x y)]
  exact kernel_le_one hβ hs u σ x y

/-- The box kernels at the actual coordinates have the same limit in mean. -/
theorem tendsto_integral_axisBox (hν : IsSelectedState β e H ν) (hβ : 0 < β)
    (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) (x y : Site) :
    Tendsto (fun n => ∫ σ, axisBox β e H (box n) u.val x y σ ∂ν.toMeasure) atTop
      (𝓝 (∫ σ, kernel β (along e H u.val) (amplitude u.val σ) x y ∂ν.toMeasure)) := by
  have hs : 0 ≤ along e H u.val := mul_nonneg hν.strength hu
  have h0 (σ : SpinConfiguration N) := amplitude_nonneg u.val σ
  have h1 (Λ : Finset Site) : ∫ σ, axisBox β e H Λ u.val x y σ ∂ν.toMeasure =
      ∫ σ, ∫ ω, boxKernel β (along e H u.val) Λ (tinted ω (amplitude u.val σ)) x y
        ∂(Frozen.law β (along e H u.val) (amplitude u.val σ)).toMeasure ∂ν.toMeasure := by
    rw [hν.integral_frozen hβ u hu (continuous_axisBox β e H Λ u.val x y)]
    simp only [axisBox, coordinate_paint]
    rfl
  have h2 (Λ : Finset Site) : Integrable (fun σ => ∫ ω, boxKernel β (along e H u.val) Λ
      (tinted ω (amplitude u.val σ)) x y ∂(Frozen.law β (along e H u.val)
        (amplitude u.val σ)).toMeasure) ν.toMeasure := by
    have hc := continuous_axisBox β e H Λ u.val x y
    refine (Frozen.integrable_reading u hβ.le e H ν hc).congr (Eventually.of_forall fun σ => ?_)
    refine (Frozen.integral_frozenLaw u β e H σ hc).trans ?_
    simp only [axisBox, coordinate_paint]
    rfl
  have h3 : Tendsto (fun n => ∫ σ, boxKernel β (along e H u.val) (box n) (amplitude u.val σ) x y
      ∂ν.toMeasure) atTop
        (𝓝 (∫ σ, kernel β (along e H u.val) (amplitude u.val σ) x y ∂ν.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (integrable_boxKernel hβ.le hs u (box n) x y).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun σ => ?_)
      (Eventually.of_forall fun σ => (tendsto_boxKernel hβ.le hs (h0 σ) x y).comp tendsto_box)
    rw [Real.norm_of_nonneg (boxKernel_nonneg hβ.le _ _ _ x y)]
    exact (boxKernel_le_mul hβ.le hs (h0 σ) _ x y).trans (amplitude_mul_le_one u σ x y)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds (fun n => ?_) fun n => ?_
  · refine le_trans (integral_mono (integrable_boxKernel hβ.le hs u (box n) x y) (h2 (box n))
      fun σ => boxKernel_le_integral hβ.le hs (h0 σ) (box n) x y) (h1 (box n)).symm.le
  · exact (h1 (box n)).trans_le (integral_mono (h2 (box n)) (integrable_kernel hβ.le hs u x y)
      fun σ => integral_boxKernel_le hβ.le hs (h0 σ) (box n) x y)

/-- The mean of the kernel does not depend on the axis. -/
theorem integral_kernel_axis (hN : 2 ≤ N.val) (hν : IsSelectedState β e H ν) (hβ : 0 < β)
    {u w : Spin N} (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) (hw : 0 ≤ ⟪e.val, w.val⟫_ℝ) (x y : Site) :
    ∫ σ, kernel β (along e H u.val) (amplitude u.val σ) x y ∂ν.toMeasure =
      ∫ σ, kernel β (along e H w.val) (amplitude w.val σ) x y ∂ν.toMeasure := by
  refine tendsto_nhds_unique (tendsto_integral_axisBox hν hβ hu x y)
    ((tendsto_integral_axisBox hν hβ hw x y).congr fun n => ?_)
  exact integral_axisBox hN hν.gibbs (norm_eq_of_mem_sphere w) (norm_eq_of_mem_sphere u) _ x y

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
