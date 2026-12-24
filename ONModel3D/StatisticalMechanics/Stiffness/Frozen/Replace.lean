module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Resample
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Move
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The positive boundary signs at frozen projections give a stationary law.
On every cube it costs at most a surface factor against the original state, so
it is a Gibbs state of the same field, continuity/resample.md. -/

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

/-- Replace the signs along `u` by the law with positive exterior signs. -/
def replaced (u : Spin N) (hβ : 0 ≤ β) (e : Spin N) (H : ℝ)
    (ν : ProbabilityMeasure (SpinConfiguration N)) : ProbabilityMeasure (SpinConfiguration N) :=
  mixture (frozenLaw u β e H) (measurable_frozenLaw u hβ e H) ν

theorem integral_replaced (u : Spin N) (hβ : 0 ≤ β) (e : Spin N) (H : ℝ)
    (ν : ProbabilityMeasure (SpinConfiguration N)) {F : SpinConfiguration N → ℝ}
    (hF : Continuous F) : (∫ σ, F σ ∂(replaced u hβ e H ν).toMeasure) =
      ∫ σ, ∫ τ, F τ ∂(frozenLaw u β e H σ).toMeasure ∂ν.toMeasure :=
  integral_mixture (measurable_frozenLaw u hβ e H) ν hF

theorem frozenLaw_shift (u : Spin N) (hβ : 0 ≤ β) (e : Spin N) (H : ℝ) (a : Site)
    (σ : SpinConfiguration N) :
    translate a (frozenLaw u β e H σ) = frozenLaw u β e H (shift a σ) := by
  apply ext_of_observe
  intro S F
  have hc : Continuous fun τ => observe F (shift a τ) :=
    (observe F).continuous.comp (continuous_shift a)
  rw [integral_translate _ _ (observe F).continuous, integral_frozenLaw u β e H σ hc,
    integral_frozenLaw u β e H _ (observe F).continuous]
  have hb : movedBond a (bond β (amplitude u σ)) = bond β (amplitude u (shift a σ)) := by
    funext d
    change β * (|height u (σ (a + d.1))| * |height u (σ (target (a + d.1, d.2)))|) =
      β * (|height u (σ (a + d.1))| * |height u (σ (a + target d))|)
    rw [show target (a + d.1, d.2) = a + target d from add_assoc _ _ _]
  have h := integral_state_move (J := bond β (amplitude u σ))
    (bond_nonneg hβ fun x => (amplitude_mem u σ x).1)
    (site (H * ⟪e.val,u.val⟫_ℝ) (amplitude u σ)) a
    ((observe F).continuous.comp (continuous_paint_right u (shift a σ)))
  rw [hb] at h
  exact h

theorem stationary_replaced (u : Spin N) (hβ : 0 ≤ β) (e : Spin N) (H : ℝ)
    (hν : IsTranslationInvariant ν) : IsTranslationInvariant (replaced u hβ e H ν) := by
  intro a
  refine ⟨(continuous_shift a).measurable, Measure.ext fun E hE => ?_⟩
  change (replaced u hβ e H ν).toMeasure.map (shift a) E = _
  rw [Measure.map_apply (continuous_shift a).measurable hE, replaced,
    mixture_apply _ _ ((continuous_shift a).measurable hE), mixture_apply _ _ hE]
  refine Eq.trans ?_ ((hν a).lintegral_comp (measurable_frozenLaw u hβ e H E hE))
  refine lintegral_congr fun σ => ?_
  change _ = (frozenLaw u β e H (shift a σ)).toMeasure E
  rw [← frozenLaw_shift u hβ e H a σ, translate, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (continuous_shift a).measurable hE]

theorem tendsto_frozen (u : Spin N) (hβ : 0 ≤ β) (e : Spin N) (H : ℝ) (σ : SpinConfiguration N)
    {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    Tendsto (fun Λ => plus Λ (bond β (amplitude u σ))
      (site (H * ⟪e.val,u.val⟫_ℝ) (amplitude u σ)) fun ω => F (paint u σ ω)) atTop
      (𝓝 (∫ τ, F τ ∂(frozenLaw u β e H σ).toMeasure)) := by
  rw [integral_frozenLaw u β e H σ hF]
  exact Frozen.tendsto_plus (bond_nonneg hβ fun x => (amplitude_mem u σ x).1) _
    (hF.comp (continuous_paint_right u σ))

theorem abs_bond_le (hβ : 0 ≤ β) (u : Spin N) (σ : SpinConfiguration N) (d : LatticeBond) :
    |bond β (amplitude u σ) d| ≤ β := by
  have h1 := amplitude_mem u σ d.1
  have h2 := amplitude_mem u σ (target d)
  rw [abs_of_nonneg (bond_nonneg hβ (fun x => (amplitude_mem u σ x).1) d)]
  exact mul_le_of_le_one_right hβ ((mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1))

theorem frozen_le_surface (u : Spin N) (hβ : 0 ≤ β) (e : Spin N) (H : ℝ) (Λ : Finset Site)
    (σ : SpinConfiguration N) {F : SpinConfiguration N → ℝ} (hF : Continuous F)
    (hp : ∀ σ, 0 ≤ F σ) (hd : DependsOn F (Λ : Set Site)) :
    (∫ τ, F τ ∂(frozenLaw u β e H σ).toMeasure) ≤
      Real.exp (4 * β * (crossing Λ).card) * signUpdate u β e H Λ F σ := by
  refine le_of_tendsto (tendsto_frozen u hβ e H σ hF) ?_
  filter_upwards [eventually_ge_atTop Λ] with Ω hΩ
  refine plus_le_surface hΩ (abs_bond_le hβ u σ) _ (signs u σ) (fun ω => hp _) fun ω η h => ?_
  exact hd fun x hx => congrArg (fun b => Sign.flip u b (upper u (σ x))) (h x hx)

theorem measurable_reading (u : Spin N) (hβ : 0 ≤ β) (e : Spin N) (H : ℝ)
    {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    Measurable fun σ => ∫ τ, F τ ∂(frozenLaw u β e H σ).toMeasure := by
  refine measurable_of_tendsto_metrizable (fun n => ?_)
    (tendsto_pi_nhds.mpr fun σ => (tendsto_frozen u hβ e H σ hF).comp tendsto_box)
  refine Finset.measurable_sum _ fun b _ => Measurable.mul ?_ ?_
  · exact (hF.comp ((continuous_paint u).comp
      (continuous_id.prodMk continuous_const))).measurable
  · exact measurable_chance (fun d => ((measurable_amplitude u _).mul
      (measurable_amplitude u _)).const_mul _)
      (fun x => (measurable_amplitude u x).const_mul _) _ _ b

theorem integrable_reading (u : Spin N) (hβ : 0 ≤ β) (e : Spin N) (H : ℝ)
    (ν : ProbabilityMeasure (SpinConfiguration N)) {F : SpinConfiguration N → ℝ}
    (hF : Continuous F) :
    Integrable (fun σ => ∫ τ, F τ ∂(frozenLaw u β e H σ).toMeasure) ν.toMeasure := by
  let G : C(SpinConfiguration N,ℝ) := ⟨F,hF⟩
  exact (integrable_const ‖G‖).mono' (Frozen.measurable_reading u hβ e H hF).aestronglyMeasurable
    (ae_of_all _ fun σ => integral_bound (frozenLaw u β e H σ) G)

theorem surface_replaced (u : Spin N) (hβ : 0 ≤ β) (hν : IsFieldGibbs β e H ν) :
    SurfaceBound (replaced u hβ e H ν) ν := by
  refine ⟨24 * β, fun r F hc hp hd => ?_⟩
  rw [integral_replaced u hβ e H ν hc, ← integral_signUpdate hν u (box (r+1)) hc,
    ← integral_const_mul]
  have hs := continuous_signUpdate u β e H (box (r+1)) hc
  refine integral_mono (Frozen.integrable_reading u hβ e H ν hc)
    ((hs.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _) fun σ => ?_
  refine (frozen_le_surface u hβ e H (box (r+1)) σ hc hp hd).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) ?_)
  · have h : ((crossing (box (r+1))).card : ℝ) ≤ 6 * ((box (r+1) \ box r).card : ℝ) := by
      exact_mod_cast crossing_box r
    have := mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hβ)
    linarith only [this]
  · exact average_nonneg (fun b => (Frozen.chance_pos _ _ _ _ b).le) fun b => hp _

/-- The replaced law is a Gibbs state of the same field. -/
theorem gibbs_replaced (u : Spin N) (hβ : 0 ≤ β) (ht : IsTranslationInvariant ν)
    (hν : IsFieldGibbs β e H ν) : IsFieldGibbs β e H (replaced u hβ e H ν) :=
  fieldGibbs_of_surface (surface_replaced u hβ hν) (stationary_replaced u hβ e H ht) hν

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
