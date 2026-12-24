module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Mean
public import ONModel3D.StatisticalMechanics.ExternalField.Recovery.Direction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! On an axis orthogonal to the field all conditional mean signs vanish, so the
kernel of this axis is its two-point function. By the independence of the axis
this gives the mean of the kernel on every axis,
continuity/scalar-variance/transport.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Frozen (IsSelectedState)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β H : ℝ} {e u : Spin N} {x y : Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem continuous_coordinate_at (p : SpinSpace N) (x : Site) :
    Continuous fun σ : SpinConfiguration N => coordinate p σ x :=
  (continuous_apply x).comp (continuous_coordinate p)

theorem integrable_spin {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    Integrable F ν.toMeasure := hF.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_coordinate (ht : IsTranslationInvariant ν) (p : SpinSpace N) (x : Site) :
    ∫ σ, coordinate p σ x ∂ν.toMeasure = ⟪p, magnetization ν⟫_ℝ := by
  rw [Frozen.inner_magnetization]
  have h := integral_map (μ := ν.toMeasure) (ht x).measurable.aemeasurable
    (Frozen.continuous_component (N := N) p).aestronglyMeasurable
  rw [(ht x).map_eq] at h
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun σ => ?_)) h.symm
  change ⟪p, (σ x).val⟫_ℝ = ⟪p, (σ (x + 0)).val⟫_ℝ
  rw [add_zero]

/-- The mean of the conditional mean is the magnetization on the axis. -/
theorem integral_height (hν : IsSelectedState β e H ν) (hβ : 0 < β)
    (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) (x : Site) :
    ∫ σ, height β (along e H u.val) (amplitude u.val σ) x ∂ν.toMeasure =
      ⟪u.val, magnetization ν⟫_ℝ := by
  rw [← integral_coordinate hν.stationary u.val x,
    hν.integral_frozen hβ u hu (continuous_coordinate_at u.val x)]
  simp only [coordinate_paint, tinted, integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun σ => mul_comm _ _)

theorem integral_pair (hν : IsSelectedState β e H ν) (hβ : 0 < β)
    (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) (x y : Site) :
    ∫ σ, amplitude u.val σ x * amplitude u.val σ y *
        correlation β (along e H u.val) (amplitude u.val σ) x y ∂ν.toMeasure =
      ∫ σ, coordinate u.val σ x * coordinate u.val σ y ∂ν.toMeasure := by
  refine Eq.trans ?_ (hν.integral_frozen hβ u hu
    ((continuous_coordinate_at u.val x).mul (continuous_coordinate_at u.val y))).symm
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [Pi.mul_apply, coordinate_paint, tinted, correlation, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)

theorem measurable_law_reading (hβ : 0 ≤ β) (s : ℝ) (u : Spin N) {F : (Site → Bool) → ℝ}
    (hF : Continuous F) :
    Measurable fun σ : SpinConfiguration N => ∫ ω, F ω ∂(Frozen.law β s (amplitude u.val σ)).toMeasure :=
  Frozen.measurable_integral_state (fun σ => Frozen.bond_nonneg hβ (amplitude_nonneg u.val σ))
    (fun _ => ((Frozen.measurable_amplitude u _).mul (Frozen.measurable_amplitude u _)).const_mul _)
    (fun x => (Frozen.measurable_amplitude u x).const_mul _) hF

theorem measurable_magnet (hβ : 0 ≤ β) (s : ℝ) (u : Spin N) (x : Site) :
    Measurable fun σ : SpinConfiguration N => magnet β s (amplitude u.val σ) x :=
  measurable_law_reading hβ s u (Frozen.continuous_sign x)

theorem measurable_correlation (hβ : 0 ≤ β) (s : ℝ) (u : Spin N) (x y : Site) :
    Measurable fun σ : SpinConfiguration N => correlation β s (amplitude u.val σ) x y :=
  measurable_law_reading hβ s u (continuous_pair x y)

theorem measurable_amplitude (u : Spin N) (x : Site) :
    Measurable fun σ : SpinConfiguration N => amplitude u.val σ x := Frozen.measurable_amplitude u x

theorem measurable_height (hβ : 0 ≤ β) (s : ℝ) (u : Spin N) (x : Site) :
    Measurable fun σ : SpinConfiguration N => height β s (amplitude u.val σ) x :=
  (measurable_amplitude u x).mul (measurable_magnet hβ s u x)

theorem height_le_one (β s : ℝ) (u : Spin N) (σ : SpinConfiguration N) (x : Site) :
    height β s (amplitude u.val σ) x ≤ 1 :=
  (height_le (amplitude_nonneg _ σ) x).trans (amplitude_mem u σ x).2

theorem integrable_height (hβ : 0 ≤ β) {s : ℝ} (hs : 0 ≤ s) (u : Spin N) (x : Site) :
    Integrable (fun σ => height β s (amplitude u.val σ) x) ν.toMeasure := by
  refine Integrable.of_bound (measurable_height hβ s u x).aestronglyMeasurable 1
    (Eventually.of_forall fun σ => ?_)
  rw [Real.norm_of_nonneg (height_nonneg hβ hs (amplitude_nonneg _ σ) x)]
  exact height_le_one β s u σ x

/-- The magnetization has no component orthogonal to the field. -/
theorem inner_magnetization_eq_zero (hν : IsSelectedState β e H ν) {f : SpinSpace N}
    (hf : ⟪e.val, f⟫_ℝ = 0) : ⟪f, magnetization ν⟫_ℝ = 0 := by
  have h : ∃ c : ℝ, magnetization ν = c • e.val := by
    rcases hν.strength.eq_or_lt with h0 | hH
    · exact ⟨_, hν.mean h0.symm⟩
    · exact ⟨_, ExternalField.Recovery.magnetization_direction hH hν.stationary hν.gibbs⟩
  obtain ⟨c, hc⟩ := h
  rw [hc, real_inner_smul_right, real_inner_comm, hf, mul_zero]

/-- The conditional means vanish on an axis orthogonal to the field. -/
theorem ae_height_eq_zero (hν : IsSelectedState β e H ν) (hβ : 0 < β)
    (hu : ⟪e.val, u.val⟫_ℝ = 0) (x : Site) :
    ∀ᵐ σ ∂ν.toMeasure, height β (along e H u.val) (amplitude u.val σ) x = 0 := by
  have hs : 0 ≤ along e H u.val := mul_nonneg hν.strength hu.ge
  refine (integral_eq_zero_iff_of_nonneg
    (fun σ => height_nonneg hβ.le hs (amplitude_nonneg _ σ) x)
      (integrable_height hβ.le hs u x)).mp ?_
  rw [integral_height hν hβ hu.ge x, inner_magnetization_eq_zero hν hu]

/-- The mean of the marked kernel of any axis is the two-point function of any
axis orthogonal to the field. This includes the state without a field. -/
theorem integral_kernel (hN : 2 ≤ N.val) (hν : IsSelectedState β e H ν) (hβ : 0 < β)
    {f : Spin N} (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) (hf : ⟪e.val, f.val⟫_ℝ = 0) (x y : Site) :
    ∫ σ, kernel β (along e H u.val) (amplitude u.val σ) x y ∂ν.toMeasure =
      ∫ σ, coordinate f.val σ x * coordinate f.val σ y ∂ν.toMeasure := by
  rw [integral_kernel_axis hN hν hβ hu hf.ge x y, ← integral_pair hν hβ hf.ge x y]
  have hs : 0 ≤ along e H f.val := mul_nonneg hν.strength hf.ge
  refine integral_congr_ae ?_
  filter_upwards [ae_height_eq_zero hν hβ hf x] with σ hσ
  refine le_antisymm (kernel_le hβ.le hs (amplitude_nonneg _ σ) x y) ?_
  have h := mul_correlation_sub_kernel_le hβ.le hs (amplitude_nonneg f.val σ) x y
  rw [hσ, zero_mul] at h
  exact sub_nonpos.mp h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
