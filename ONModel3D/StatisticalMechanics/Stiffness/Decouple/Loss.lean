module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Empty
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Kernel
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Avoid
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Bridge
public import ONModel3D.StatisticalMechanics.Stiffness.Window.Pure

/-! The mean weight of the marked paths which leave a finite region is at most
the pairing of the predictions of both ends from the spins outside the region,
continuity/predict-ward.md (1), in an ordered phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Filter MeasureTheory
open Color
open ExternalField
open Frozen (IsSelectedState)
open LeeYang (mean)
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {e u w f : Spin N} {S : Finset Site} {x y : Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- One component of one spin. -/
def component (f : Spin N) (x : Site) : C(SpinConfiguration N, ℝ) :=
  ⟨fun σ => ⟪f.val, (σ x).val⟫_ℝ, continuous_const.inner
    (continuous_subtypeVal.comp (continuous_apply x))⟩

theorem resample_eq_mean (e : Spin N) (F : C(SpinConfiguration N, ℝ)) (σ : SpinConfiguration N) :
    resample β S F σ = mean (Mark.spinAction (Color.inner β S)
      (boundary β e 0 S fun z => (σ z).val)) fun η => F (fillRegion S σ η) := by
  rw [← fieldResample_zero β e]
  exact fieldExpectation_eq β e 0 S _ _

/-- The pairing of the predictions is at least the two-point function without the
paths inside the region. -/
theorem integral_component_le (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hg : IsGibbsState β ν) (e p f : Spin N)
    (S : Finset Site) (x y : Site) :
    ∫ σ, component f x σ * component f y σ ∂ν.toMeasure -
        ∫ σ, axisBox β e 0 S p.val x y σ ∂ν.toMeasure ≤
      ∫ σ, resample β S (component f x) σ * resample β S (component f y) σ ∂ν.toMeasure := by
  let X := component f x
  let Y := component f y
  let A : C(SpinConfiguration N, ℝ) := ⟨_, continuous_axisBox β e 0 S p.val x y⟩
  have hi (F : C(SpinConfiguration N, ℝ)) : Integrable F ν.toMeasure :=
    F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  let RX : C(SpinConfiguration N, ℝ) := ⟨_, continuous_resample β S X⟩
  let RY : C(SpinConfiguration N, ℝ) := ⟨_, continuous_resample β S Y⟩
  let RA : C(SpinConfiguration N, ℝ) := ⟨_, continuous_resample β S A⟩
  let RXY : C(SpinConfiguration N, ℝ) := ⟨_, continuous_resample β S (X * Y)⟩
  have h1 : ∫ σ, X σ * Y σ ∂ν.toMeasure = ∫ σ, RXY σ ∂ν.toMeasure :=
    Window.integral_resample hg S (X * Y)
  have h2 : ∫ σ, A σ ∂ν.toMeasure = ∫ σ, RA σ ∂ν.toMeasure := Window.integral_resample hg S A
  change ∫ σ, X σ * Y σ ∂ν.toMeasure - ∫ σ, A σ ∂ν.toMeasure ≤ _
  rw [h1, h2, ← integral_sub (hi RXY) (hi RA)]
  refine integral_mono ((hi RXY).sub (hi RA)) (hi (RX * RY)) fun σ => ?_
  change RXY σ - RA σ ≤ RX σ * RY σ
  by_cases hm : x ∈ S ∧ y ∈ S
  · have hfill (z : Site) (hz : z ∈ S) (η : Pattern N S) :
        component f z (fillRegion S σ η) = ⟪f.val, (η ⟨z, hz⟩).val⟫_ℝ := by
      simp [component, fillRegion, hz]
    have h := covariance_le_mean (J := Color.inner β S)
      (H := boundary β e 0 S fun z => (σ z).val) hN (inner_symm β S) (inner_nonneg hβ)
      (norm_eq_of_mem_sphere p) (norm_eq_of_mem_sphere f) (norm_eq_of_mem_sphere f)
      ⟨x, hm.1⟩ ⟨y, hm.2⟩
    have e1 : RXY σ = mean _ _ := resample_eq_mean e (X * Y) σ
    have e2 : RX σ = mean _ _ := resample_eq_mean e X σ
    have e3 : RY σ = mean _ _ := resample_eq_mean e Y σ
    have e4 : RA σ = mean _ _ := resample_eq_mean e A σ
    simp only [X, Y, ContinuousMap.mul_apply, hfill x hm.1, hfill y hm.2] at e1 e2 e3
    simp only [A, ContinuousMap.coe_mk, axisBox_fill hm.1 hm.2] at e4
    rw [e1, e2, e3, e4]
    linarith only [h]
  · have hA : RA σ = 0 := by
      have : A = 0 := by
        ext τ
        exact boxKernel_out β _ _ hm
      change resample β S A σ = 0
      rw [this]
      simp [resample, finiteExpectation]
    rw [hA, sub_zero]
    have hout (z : Site) (hz : z ∉ S) (τ : SpinConfiguration N) (η : Pattern N S) :
        component f z (fillRegion S τ η) = component f z τ := by simp [component, fillRegion, hz]
    have hone (z : Site) (hz : z ∉ S) : resample β S (component f z) σ = component f z σ := by
      have h := resample_mul_exterior β S 1 (component f z) (hout z hz) σ
      rw [one_mul] at h
      rw [h, ← integral_updateLaw]
      simp
    rcases not_and_or.mp hm with hx | hy
    · refine le_of_eq ?_
      change resample β S (X * Y) σ = resample β S X σ * resample β S Y σ
      rw [mul_comm X, resample_mul_exterior β S Y X (hout x hx), hone x hx, mul_comm]
    · refine le_of_eq ?_
      change resample β S (X * Y) σ = resample β S X σ * resample β S Y σ
      rw [resample_mul_exterior β S X Y (hout y hy), hone y hy]

/-- The mean of the inner kernel is the mean box kernel at the actual coordinates. -/
theorem integral_inside (hν : IsSelectedState β e 0 ν) (hβ : 0 < β) (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ)
    (S : Finset Site) (x y : Site) :
    ∫ σ, inside β 0 S (amplitude u.val σ) x y ∂ν.toMeasure =
      ∫ σ, axisBox β e 0 S u.val x y σ ∂ν.toMeasure := by
  rw [hν.integral_frozen hβ u hu (continuous_axisBox β e 0 S u.val x y)]
  simp only [axisBox, coordinate_paint, zero_mul]
  rfl

theorem frozen_axisBox (β : ℝ) (u : Spin N) (S : Finset Site) (x y : Site)
    (σ : SpinConfiguration N) :
    ∫ τ, axisBox β u 0 S u.val x y τ ∂(Frozen.frozenLaw u β u 0 σ).toMeasure =
      inside β 0 S (amplitude u.val σ) x y := by
  refine (Frozen.integral_frozenLaw u β u 0 σ (continuous_axisBox β u 0 S u.val x y)).trans ?_
  simp only [axisBox, coordinate_paint, zero_mul]
  rfl

theorem integrable_inside (hβ : 0 ≤ β) (u : Spin N) (S : Finset Site) (x y : Site) :
    Integrable (fun σ => inside β 0 S (amplitude u.val σ) x y) ν.toMeasure :=
  (Frozen.integrable_reading u hβ u 0 ν (continuous_axisBox (N := N) β u 0 S u.val x y)).congr
    (Eventually.of_forall fun σ => frozen_axisBox β u S x y σ)

theorem measurable_inside (hβ : 0 ≤ β) (u : Spin N) (S : Finset Site) (x y : Site) :
    Measurable fun σ => inside β 0 S (amplitude u.val σ) x y := by
  have h := ((Frozen.stronglyMeasurable_frozen u hβ u 0
    (continuous_axisBox (N := N) β u 0 S u.val x y).measurable).mono (Frozen.projected_le u)).measurable
  simp only [frozen_axisBox] at h
  exact h

/-- The paths which leave the region. The axis f is orthogonal to the mean. -/
theorem integral_kernel_sub_inside_le (hN : 2 ≤ N.val) (hν : IsSelectedState β e 0 ν) (hβ : 0 < β)
    (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) (hf : ⟪e.val, f.val⟫_ℝ = 0) (S : Finset Site) (x y : Site) :
    ∫ σ, (kernel β 0 (amplitude u.val σ) x y - inside β 0 S (amplitude u.val σ) x y) ∂ν.toMeasure ≤
      ∫ σ, resample β S (component f x) σ * resample β S (component f y) σ ∂ν.toMeasure := by
  rw [integral_sub (integrable_kernel hβ.le le_rfl u x y) (integrable_inside hβ.le u S x y),
    integral_inside hν hβ hu]
  have h := integral_kernel hN hν hβ hu hf x y
  simp only [zero_mul] at h
  rw [h]
  exact integral_component_le hN hβ.le (isFieldGibbs_zero.mp hν.gibbs) e u f S x y

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
