module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Replace
public import ONModel3D.StatisticalMechanics.ExternalField.Result
public import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Basic
public import ONModel3D.StatisticalMechanics.ExternalField.Removal.Zero
import Mathlib.Tactic.Linarith

/-! The conditional law of the signs along an axis, given the orthogonal
projection, is the law with positive exterior signs. This holds for a
stationary state of a positive field and for a state of maximal mean without a
field, provided the mean has a nonnegative component along the axis,
continuity/scalar-variance/projection.md and field.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical Topology InnerProductSpace
open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
open Sign (height foot upper height_upper foot_signs)

variable {N : ℕ+} {β H : ℝ} {e u : Spin N} {Λ : Finset Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {σ τ : SpinConfiguration N}

/-- A stationary Gibbs state selected by a field of strength `H` along `e`.
Without a field its mean has maximal length and direction `e`. -/
structure IsSelectedState (β : ℝ) (e : Spin N) (H : ℝ)
    (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  strength : 0 ≤ H
  stationary : IsTranslationInvariant ν
  gibbs : IsFieldGibbs β e H ν
  mean : H = 0 → magnetization ν = spontaneousMagnetization N β • e.val
  dimension : 0 < H → 2 ≤ N.val

theorem inner_magnetization (ν : ProbabilityMeasure (SpinConfiguration N)) (v : SpinSpace N) :
    ⟪v, magnetization ν⟫_ℝ = ∫ σ, ⟪v, (σ 0).val⟫_ℝ ∂ν.toMeasure :=
  (readings_directionTest ν v).symm

theorem continuous_component (v : SpinSpace N) :
    Continuous fun σ : SpinConfiguration N => ⟪v, (σ 0).val⟫_ℝ :=
  continuous_const.inner (continuous_spin N 0)

/-- The conditional expectation in a finite region with positive exterior signs. -/
def region (u : Spin N) (β : ℝ) (e : Spin N) (H : ℝ) (Λ : Finset Site)
    (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) : ℝ :=
  plus Λ (bond β (amplitude u σ)) (site (H * ⟪e.val,u.val⟫_ℝ) (amplitude u σ))
    fun ω => F (paint u σ ω)

theorem measurable_region (u : Spin N) (β : ℝ) (e : Spin N) (H : ℝ) (Λ : Finset Site)
    {F : SpinConfiguration N → ℝ} (hF : Continuous F) : Measurable (region u β e H Λ F) := by
  refine Finset.measurable_sum _ fun b _ => Measurable.mul ?_ ?_
  · exact (hF.comp ((continuous_paint u).comp
      (continuous_id.prodMk continuous_const))).measurable
  · exact measurable_chance (fun _ => ((measurable_amplitude u _).mul
      (measurable_amplitude u _)).const_mul _)
      (fun x => (measurable_amplitude u x).const_mul _) _ _ b

theorem abs_region_le (u : Spin N) (β : ℝ) (e : Spin N) (H : ℝ) (Λ : Finset Site)
    (F : C(SpinConfiguration N,ℝ)) (σ : SpinConfiguration N) :
    |region u β e H Λ F σ| ≤ ‖F‖ := by
  have hb (τ) : |F τ| ≤ ‖F‖ := F.norm_coe_le_norm τ
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact (average_const (sum_chance _ _ _ _) (-‖F‖)).symm.trans_le (average_mono
      (fun b => (Frozen.chance_pos _ _ _ _ b).le) fun b => (abs_le.mp (hb _)).1)
  · exact (average_mono (fun b => (Frozen.chance_pos _ _ _ _ b).le)
      fun b => (abs_le.mp (hb _)).2).trans_eq (average_const (sum_chance _ _ _ _) ‖F‖)

theorem tendsto_integral_region (u : Spin N) (hβ : 0 ≤ β) (e : Spin N) (H : ℝ)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (F : C(SpinConfiguration N,ℝ)) :
    Tendsto (fun n => ∫ σ, region u β e H (box n) F σ ∂ν.toMeasure) atTop
      (𝓝 (∫ σ, F σ ∂(replaced u hβ e H ν).toMeasure)) := by
  rw [integral_replaced u hβ e H ν F.continuous]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
    (fun n => (measurable_region u β e H (box n) F.continuous).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun σ => abs_region_le u β e H (box n) F σ)
    (ae_of_all _ fun σ => (tendsto_frozen u hβ e H σ F.continuous).comp tendsto_box)

/-- The replacement increases every reading that increases with the signs. -/
theorem integral_le_replaced (u : Spin N) (hβ : 0 ≤ β) (hν : IsFieldGibbs β e H ν)
    (F : C(SpinConfiguration N,ℝ)) (hm : ∀ σ, Monotone fun ω => F (paint u σ ω)) :
    (∫ σ, F σ ∂ν.toMeasure) ≤ ∫ σ, F σ ∂(replaced u hβ e H ν).toMeasure := by
  refine ge_of_tendsto' (tendsto_integral_region u hβ e H ν F) fun n => ?_
  rw [← integral_signUpdate hν u (box n) F.continuous]
  refine integral_mono ((continuous_signUpdate u β e H (box n)
    F.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
    (Integrable.of_bound (measurable_region u β e H (box n) F.continuous).aestronglyMeasurable ‖F‖
      (ae_of_all _ fun σ => abs_region_le u β e H (box n) F σ)) fun σ => ?_
  exact sample_mono (bond_nonneg hβ fun x => (amplitude_mem u σ x).1) (box n) _
    (fun x => Bool.le_true _) (hm σ)

/-- The replacement does not decrease the mean along the axis. -/
theorem mean_le_replaced (u : Spin N) (hβ : 0 ≤ β) (hν : IsFieldGibbs β e H ν) :
    ⟪u.val, magnetization ν⟫_ℝ ≤ ⟪u.val, magnetization (replaced u hβ e H ν)⟫_ℝ := by
  rw [inner_magnetization, inner_magnetization]
  refine integral_le_replaced u hβ hν ⟨_, continuous_component u.val⟩ fun σ ω η h => ?_
  change height u (paint u σ ω 0) ≤ height u (paint u σ η 0)
  rw [height_paint, height_paint]
  exact mul_le_mul_of_nonneg_left (sign_mono (h 0)) (amplitude_mem u σ 0).1

/-- The replacement keeps every component of the mean orthogonal to the axis. -/
theorem mean_replaced_orthogonal (u : Spin N) (hβ : 0 ≤ β) (e : Spin N) (H : ℝ)
    (ν : ProbabilityMeasure (SpinConfiguration N)) {v : SpinSpace N} (hv : ⟪v, u.val⟫_ℝ = 0) :
    ⟪v, magnetization (replaced u hβ e H ν)⟫_ℝ = ⟪v, magnetization ν⟫_ℝ := by
  rw [inner_magnetization, inner_magnetization,
    integral_replaced u hβ e H ν (continuous_component v)]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  have h (s : Spin N) : ⟪v, s.val⟫_ℝ = ⟪v, foot u s⟫_ℝ := by
    rw [foot, inner_sub_right, real_inner_smul_right, hv, mul_zero, sub_zero]
  change (∫ τ, ⟪v, (τ 0).val⟫_ℝ ∂(frozenLaw u β e H σ).toMeasure) = ⟪v, (σ 0).val⟫_ℝ
  rw [integral_frozenLaw u β e H σ (continuous_component v)]
  simp only [h, foot_paint, integral_const, probReal_univ, one_smul]

theorem mean_replaced (u : Spin N) (hβ : 0 ≤ β) (e : Spin N) (H : ℝ)
    (ν : ProbabilityMeasure (SpinConfiguration N)) :
    magnetization (replaced u hβ e H ν) = magnetization ν +
      (⟪u.val, magnetization (replaced u hβ e H ν)⟫_ℝ - ⟪u.val, magnetization ν⟫_ℝ) • u.val := by
  refine ext_inner_left ℝ fun v => ?_
  have hu : ⟪u.val, u.val⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have hv : ⟪v - ⟪v, u.val⟫_ℝ • u.val, u.val⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, hu, mul_one, sub_self]
  have h := mean_replaced_orthogonal u hβ e H ν hv
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at h
  rw [inner_add_right, real_inner_smul_right]
  linarith only [h]

/-- The conditional law of the signs is the law with positive exterior signs. -/
theorem IsSelectedState.replaced_eq (hν : IsSelectedState β e H ν) (hβ : 0 < β) (u : Spin N)
    (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) : replaced u hβ.le e H ν = ν := by
  have ht := stationary_replaced u hβ.le e H hν.stationary
  have hg := gibbs_replaced u hβ.le hν.stationary hν.gibbs
  rcases hν.strength.eq_or_lt with h0 | hH
  · subst h0
    have hm := hν.mean rfl
    have hg0 := isFieldGibbs_zero.mp hg
    let t := ⟪u.val, magnetization ν⟫_ℝ
    let s := ⟪u.val, magnetization (replaced u hβ.le e 0 ν)⟫_ℝ
    have hst : t ≤ s := mean_le_replaced u hβ.le hν.gibbs
    have hM := (spontaneousMagnetization_mem_Icc N β).1
    have ht0 : 0 ≤ t := by
      unfold t
      rw [hm, real_inner_smul_right, real_inner_comm]
      exact mul_nonneg hM hu
    have hr := mean_replaced u hβ.le e 0 ν
    have hn : ‖magnetization (replaced u hβ.le e 0 ν)‖ ≤ ‖magnetization ν‖ := by
      refine (norm_magnetization_le ht hg0).trans_eq ?_
      rw [hm, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hM]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hexp : ‖magnetization ν + (s-t) • u.val‖^2 =
        ‖magnetization ν‖^2 + 2 * ((s-t) * t) + (s-t)^2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_eq_abs, sq_abs, real_inner_comm]
    rw [hr] at hsq
    change ‖magnetization ν + (s-t) • u.val‖^2 ≤ _ at hsq
    rw [hexp] at hsq
    have hz : s - t = 0 := by
      have h1 : 0 ≤ (s-t) * t := mul_nonneg (sub_nonneg.mpr hst) ht0
      exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith only [hsq, h1])
        (sq_nonneg _))
    have he : magnetization (replaced u hβ.le e 0 ν) = magnetization ν := by
      rw [hr]
      change _ + (s-t) • u.val = _
      rw [hz, zero_smul, add_zero]
    exact ((zeroState_iff hβ e _).mp ⟨ht, hg0, he.trans hm⟩).trans
      ((zeroState_iff hβ e _).mp ⟨hν.stationary, isFieldGibbs_zero.mp hν.gibbs, hm⟩).symm
  · have h := (selectsPhases (hν.dimension hH)).positive β hβ e H hH
    exact ((h _).mp ⟨ht, hg⟩).trans ((h _).mp ⟨hν.stationary, hν.gibbs⟩).symm

theorem IsSelectedState.integral_frozen (hν : IsSelectedState β e H ν) (hβ : 0 < β) (u : Spin N)
    (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    (∫ σ, F σ ∂ν.toMeasure) = ∫ σ, ∫ ω, F (paint u σ ω)
      ∂(law β (H * ⟪e.val,u.val⟫_ℝ) (amplitude u σ)).toMeasure ∂ν.toMeasure := by
  have h := integral_replaced u hβ.le e H ν hF
  rw [hν.replaced_eq hβ u hu] at h
  simpa only [integral_frozenLaw u β e H _ hF] using h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
