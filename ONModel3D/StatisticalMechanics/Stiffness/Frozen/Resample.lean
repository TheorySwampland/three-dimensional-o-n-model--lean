module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Paint
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Surface
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Measurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every Gibbs state of a homogeneous field is unchanged when the signs along
an axis are resampled in a finite region at frozen projections,
continuity/resample.md. -/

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

theorem update_tilt_pos (u : Spin N) (β : ℝ) (e : Spin N) (H : ℝ) (Λ : Finset Site)
    (σ : SpinConfiguration N) : 0 < update u β Λ (tilt e H Λ) σ :=
  Finset.sum_pos (fun b _ => mul_pos (tilt_pos e H Λ _)
    (QuantumFieldTheory.SpinField.Critical.Replacement.chance_pos u β σ b))
    Finset.univ_nonempty

theorem continuous_signUpdate (u : Spin N) (β : ℝ) (e : Spin N) (H : ℝ) (Λ : Finset Site)
    {F : SpinConfiguration N → ℝ} (hF : Continuous F) : Continuous (signUpdate u β e H Λ F) := by
  rw [show signUpdate u β e H Λ F = _ from funext (signUpdate_eq u β e H Λ F)]
  exact (continuous_update u β Λ (hF.mul (tilt e H Λ).continuous)).div
    (continuous_update u β Λ (tilt e H Λ).continuous) fun σ => (update_tilt_pos u β e H Λ σ).ne'

theorem signUpdate_assign (u : Spin N) (β : ℝ) (e : Spin N) (H : ℝ) (Λ : Finset Site)
    (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) (b : ↥Λ → Bool) :
    signUpdate u β e H Λ F (assign u σ b) = signUpdate u β e H Λ F σ := by
  have ha : amplitude u (assign u σ b) = amplitude u σ :=
    amplitude_of_projection (projection_assign u σ b)
  have hp : paint u (assign u σ b) = paint u σ := paint_of_projection (projection_assign u σ b)
  have hm (c : ↥Λ → Bool) : merge (signs u (assign u σ b)) c = merge (signs u σ) c := by
    funext x
    by_cases hx : x ∈ Λ
    · rw [merge_in _ _ hx, merge_in _ _ hx]
    · rw [merge_out _ _ hx, merge_out _ _ hx, signs, signs, assign_out u σ b hx]
  simp only [signUpdate, ha, hp, sample, average, Frozen.chance, partition, hm]

theorem fieldResample_signUpdate (u : Spin N) (β : ℝ) (e : Spin N) (H : ℝ) (Λ : Finset Site)
    (F : C(SpinConfiguration N,ℝ)) (σ : SpinConfiguration N) :
    fieldResample β e H Λ ⟨signUpdate u β e H Λ F, continuous_signUpdate u β e H Λ F.continuous⟩ σ =
      fieldResample β e H Λ F σ := by
  rw [fieldResample_eq, fieldResample_eq]
  refine congrArg (· / _) ?_
  rw [← resample_update u β Λ (F * tilt e H Λ) σ, ← resample_update u β Λ (_ * tilt e H Λ) σ]
  congr 1
  ext τ
  have h : update u β Λ (fun τ => signUpdate u β e H Λ F τ * tilt e H Λ τ) τ =
      signUpdate u β e H Λ F τ * update u β Λ (tilt e H Λ) τ := by
    rw [update, update, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [signUpdate_assign, mul_assoc]
  change update u β Λ (fun τ => signUpdate u β e H Λ F τ * tilt e H Λ τ) τ =
    update u β Λ (fun τ => F τ * tilt e H Λ τ) τ
  rw [h, signUpdate_eq, div_mul_cancel₀ _ (update_tilt_pos u β e H Λ τ).ne']

theorem integral_signUpdate (hν : IsFieldGibbs β e H ν) (u : Spin N) (Λ : Finset Site)
    {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    (∫ σ, signUpdate u β e H Λ F σ ∂ν.toMeasure) = ∫ σ, F σ ∂ν.toMeasure := by
  have h1 := integral_fieldResample hν Λ
    ⟨signUpdate u β e H Λ F, continuous_signUpdate u β e H Λ hF⟩
  have h2 := integral_fieldResample hν Λ ⟨F, hF⟩
  exact h1.symm.trans ((integral_congr_ae (ae_of_all _ fun σ =>
    fieldResample_signUpdate u β e H Λ ⟨F, hF⟩ σ)).trans h2)

/-- The law of the spins whose signs along `u` are positive outside large
regions, at the projection of `σ`. -/
def frozenLaw (u : Spin N) (β : ℝ) (e : Spin N) (H : ℝ) (σ : SpinConfiguration N) :
    ProbabilityMeasure (SpinConfiguration N) :=
  (law β (H * ⟪e.val,u.val⟫_ℝ) (amplitude u σ)).map (paint u σ)

theorem continuous_paint_right (u : Spin N) (σ : SpinConfiguration N) :
    Continuous (paint u σ) :=
  (continuous_paint u).comp (continuous_const.prodMk continuous_id)

theorem integral_frozenLaw (u : Spin N) (β : ℝ) (e : Spin N) (H : ℝ) (σ : SpinConfiguration N)
    {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    (∫ τ, F τ ∂(frozenLaw u β e H σ).toMeasure) =
      ∫ ω, F (paint u σ ω) ∂(law β (H * ⟪e.val,u.val⟫_ℝ) (amplitude u σ)).toMeasure := by
  rw [frozenLaw, ProbabilityMeasure.toMeasure_map]
  exact integral_map (continuous_paint_right u σ).measurable.aemeasurable
    hF.aestronglyMeasurable

theorem frozenLaw_of_projection (h : projection u σ = projection u τ) (β : ℝ) (e : Spin N)
    (H : ℝ) : frozenLaw u β e H σ = frozenLaw u β e H τ := by
  rw [frozenLaw, frozenLaw, amplitude_of_projection h, paint_of_projection h]

theorem measurable_amplitude (u : Spin N) (x : Site) :
    Measurable fun σ : SpinConfiguration N => amplitude u σ x :=
  ((continuous_height u).comp (continuous_apply x)).abs.measurable

theorem measurable_law (u : Spin N) (hβ : 0 ≤ β) (η : ℝ) :
    Measurable fun σ : SpinConfiguration N => (law β η (amplitude u σ)).toMeasure :=
  measurable_state (fun σ => bond_nonneg hβ fun x => (amplitude_mem u σ x).1)
    (fun _ => ((measurable_amplitude u _).mul (measurable_amplitude u _)).const_mul _)
    fun x => (measurable_amplitude u x).const_mul _

theorem measurable_frozenLaw (u : Spin N) (hβ : 0 ≤ β) (e : Spin N) (H : ℝ) :
    ∀ E, MeasurableSet E → Measurable fun σ => (frozenLaw u β e H σ).toMeasure E := by
  intro E hE
  let κ : ProbabilityTheory.Kernel (SpinConfiguration N) (Site → Bool) :=
    ⟨fun σ => (law β (H * ⟪e.val,u.val⟫_ℝ) (amplitude u σ)).toMeasure, measurable_law u hβ _⟩
  have : ProbabilityTheory.IsMarkovKernel κ :=
    ⟨fun σ => inferInstanceAs (IsProbabilityMeasure (law β _ (amplitude u σ)).toMeasure)⟩
  have h := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ)
    ((continuous_paint u).measurable hE)
  have he : (fun σ => (frozenLaw u β e H σ).toMeasure E) =
      fun σ => κ σ (Prod.mk σ ⁻¹' ((fun p : SpinConfiguration N × (Site → Bool) =>
        paint u p.1 p.2) ⁻¹' E)) := by
    funext σ
    rw [frozenLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (continuous_paint_right u σ).measurable hE]
    rfl
  rw [he]
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
