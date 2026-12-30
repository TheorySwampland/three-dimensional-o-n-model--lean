module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Readout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A pair bound for the open cells of a wide block bounds its local
comparison with the reference law. All means are taken over the free box
with the weight of the letters. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open LayerBridge.Exterior (read continuous_read)
open LayerBridge.Surface (Updates)
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Posterior
open Stress.Fixed.Gap.Report (Test)
open Block (tile region ball center width baseline referencePrior reference pinned localGap pinsets)
open Recovery.Letter.Change (free weight_test)
open StatisticalMechanics.FixedCenter.Five
open scoped ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

local instance : Nonempty Ω := ⟨exterior 0⟩

variable {c : Site} {L : ℕ} {v : Site} {J : Finset Site}
variable {I : Type} [Fintype I] {S : I × Fin 2 → Observable} (hS : ∀ u, Measurable (S u))

include hS

private theorem weighted (ν : ProbabilityMeasure Ω) (Z : Ω → ℝ) :
    (∫ σ, Z σ ∂Heat.post ν.toMeasure (table S) 1 0) * (∫ σ, likelihood S 0 σ ∂ν.toMeasure) =
      ∫ σ, Z σ * likelihood S 0 σ ∂ν.toMeasure := by
  rw [← posterior_eq_integral ν hS,Posterior.posterior]
  exact div_mul_cancel₀ _ (evidence_pos ν hS 0).ne'

private theorem post_probability (e : Pattern 2 (region c L J)) :
    IsProbabilityMeasure (Heat.post (baseline c L v J e) (table S) 1 0) :=
  Heat.probability_post _ (measurable_table hS) one_pos 0

private theorem post_test {Z : Ω → ℝ} {B : ℝ} (hZ : Test Z B) :
    Test (fun e => ∫ τ, Z τ ∂Heat.post (baseline c L v J e) (table S) 1 0) B := by
  have hl := weight_test hS
  have hzl : Test (fun σ => Z σ * likelihood S 0 σ) (B*1) := hZ.mul hl
  have hP := post_probability (c := c) (L := L) (v := v) (J := J) hS
  refine ⟨?_,fun e => hZ.mean _⟩
  have he (e) : (∫ τ, Z τ ∂Heat.post (baseline c L v J e) (table S) 1 0) =
      (∫ σ, Z σ * likelihood S 0 σ ∂baseline c L v J e) /
        ∫ σ, likelihood S 0 σ ∂baseline c L v J e := by
    let P : ProbabilityMeasure Ω := ⟨baseline c L v J e,inferInstance⟩
    exact (eq_div_iff (evidence_pos P hS 0).ne').mpr (weighted hS P Z)
  have h₁ := (hzl.1.stronglyMeasurable.integral_kernel (κ := baseline c L v J)).measurable
  have h₂ := (hl.1.stronglyMeasurable.integral_kernel (κ := baseline c L v J)).measurable
  simp only [he]
  exact h₁.div h₂

theorem reference_test {Z : Ω → ℝ} {B : ℝ} (hZ : Test Z B) :
    Test (fun σ => ∫ τ, Z τ ∂(reference c L S hS 0 v J σ).toMeasure) B :=
  (post_test hS hZ).comp (continuous_read (N := 2) (region c L J)).measurable

/-- Averaging over the reference law gives back the mean of a reading. -/
theorem reference_average {Z : Ω → ℝ} {B : ℝ} (hZ : Test Z B) :
    (∫ σ, likelihood S 0 σ * (∫ τ, Z τ ∂(reference c L S hS 0 v J σ).toMeasure)
      ∂(free c L v).toMeasure) = ∫ σ, Z σ * likelihood S 0 σ ∂(free c L v).toMeasure := by
  let X := read (N := 2) (region c L J)
  let μ := (free c L v).toMeasure
  let K := baseline c L v J
  have hx : Measurable X := (continuous_read _).measurable
  let P (e : Pattern 2 (region c L J)) : ProbabilityMeasure Ω := ⟨K e,inferInstance⟩
  let h (e : Pattern 2 (region c L J)) := ∫ τ, Z τ ∂Heat.post (P e).toMeasure (table S) 1 0
  have hl := weight_test hS
  have hzl : Test (fun σ => Z σ * likelihood S 0 σ) (B*1) := hZ.mul hl
  have hh : Test h B := post_test hS hZ
  have hF : Test (fun σ => likelihood S 0 σ * h (X σ)) (1*B) := hl.mul (hh.comp hx)
  have hdis : K ∘ₘ μ.map X = μ := disintegrate c L v J
  have hi₁ := hF.integrable μ
  have hi₂ := hzl.integrable μ
  change (∫ σ, likelihood S 0 σ * h (X σ) ∂μ) = ∫ σ, Z σ * likelihood S 0 σ ∂μ
  rw [← hdis,Measure.comp_eq_comp_const_apply] at hi₁ hi₂ ⊢
  rw [Kernel.integral_comp hi₁,Kernel.integral_comp hi₂]
  refine integral_congr_ae ?_
  filter_upwards [prior_fixed c L v J] with e he
  refine Eq.trans ?_ (weighted hS (P e) Z)
  rw [mul_comm,← integral_mul_const]
  exact integral_congr_ae (he.mono fun σ hσ => congrArg (fun x => likelihood S 0 σ * h x) hσ)

/-- Drawing the open cells again under the free law. -/
theorem pinned_average {Z : Ω → ℝ} {B : ℝ} (hZ : Test Z B) :
    (∫ σ, (∫ τ, Z τ ∂(pinned c L S hS 0 v J σ).toMeasure) * likelihood S 0 σ
      ∂(free c L v).toMeasure) = ∫ σ, Z σ * likelihood S 0 σ ∂(free c L v).toMeasure := by
  rw [← weighted hS (free c L v),← weighted hS (free c L v)]
  exact congrArg (· * _) (conditioned.updates S hS 0 (Pulse.free_updates c L v J) hZ)

/-- A pair bound for the open cells bounds the local comparison. -/
theorem localGap_le {Z : Ω → ℝ} {B : ℝ} (hZ : Test Z B)
    (hpair : ∀ σ τ : Ω, (∀ x ∈ region c L J, τ x = σ x) → ∀ f : Ω → ℝ, Test f 1 →
      DependsOn f (tile c L v : Set Site) →
      |(∫ ξ, f ξ ∂(pinned c L S hS 0 v J σ).toMeasure) -
        ∫ ξ, f ξ ∂(pinned c L S hS 0 v J τ).toMeasure| ≤
          (∫ ξ, Z ξ ∂(pinned c L S hS 0 v J σ).toMeasure) +
            ∫ ξ, Z ξ ∂(pinned c L S hS 0 v J τ).toMeasure) :
    (∫ σ, likelihood S 0 σ * localGap c L S hS 0 v J σ ∂(free c L v).toMeasure) ≤
      2 * ∫ σ, Z σ * likelihood S 0 σ ∂(free c L v).toMeasure := by
  let X := read (N := 2) (region c L J)
  let μ := (free c L v).toMeasure
  let A (σ : Ω) := ∫ ξ, Z ξ ∂(pinned c L S hS 0 v J σ).toMeasure
  let M (σ : Ω) := ∫ τ, A τ ∂(reference c L S hS 0 v J σ).toMeasure
  have hx : Measurable X := (continuous_read _).measurable
  have hl := weight_test hS
  have hA : Test A B := conditioned.test S hS 0 _ hZ
  have hgap := Block.localGap_fixed c L S hS 0 v J
  have hpoint : ∀ᵐ σ ∂μ, localGap c L S hS 0 v J σ ≤ A σ + M σ := by
    have h₁ := ae_of_ae_map hx.aemeasurable (prior_fixed c L v J)
    have h₂ := ae_of_ae_map hx.aemeasurable (prior_updates c L v J)
    filter_upwards [h₁,h₂] with σ hσ hu
    let ρ := (reference c L S hS 0 v J σ).toMeasure
    have hρ : ∀ᵐ τ ∂ρ, X τ = X σ :=
      (withDensity_absolutelyContinuous _ _ :
        ρ ≪ (referencePrior c L v J σ).toMeasure).ae_le hσ
    have hr : Measurable (read (N := 2) (tile c L v)) := (continuous_read _).measurable
    have hp₁ : IsProbabilityMeasure ((pinned c L S hS 0 v J σ).toMeasure.map (read (tile c L v))) :=
      (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
    have hp₂ : IsProbabilityMeasure (ρ.map (read (tile c L v))) :=
      (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
    refine variation_le fun g hg => ?_
    let f := g ∘ read (N := 2) (tile c L v)
    have hf : Test f 1 := hg.comp hr
    have hd : DependsOn f (tile c L v : Set Site) := fun a b h =>
      congrArg g (funext fun x => h x.val x.property)
    let a (τ : Ω) := ∫ ξ, f ξ ∂(pinned c L S hS 0 v J τ).toMeasure
    have ha : Test a 1 := conditioned.test S hS 0 _ hf
    have hs : (∫ τ, a τ ∂ρ) = ∫ τ, f τ ∂ρ :=
      conditioned.updates S hS 0 (ν := referencePrior c L v J σ) hu hf
    rw [integral_map_of_stronglyMeasurable hr hg.1.stronglyMeasurable,
      integral_map_of_stronglyMeasurable hr hg.1.stronglyMeasurable]
    change a σ - (∫ τ, f τ ∂ρ) ≤ A σ + ∫ τ, A τ ∂ρ
    have he : a σ - (∫ τ, f τ ∂ρ) = ∫ τ, (a σ - a τ) ∂ρ := by
      rw [integral_sub (integrable_const _) (ha.integrable ρ),hs,integral_const,probReal_univ,
        one_smul]
    have hA' : (∫ τ, (A σ + A τ) ∂ρ) = A σ + ∫ τ, A τ ∂ρ := by
      rw [integral_add (integrable_const _) (hA.integrable ρ),integral_const,probReal_univ,one_smul]
    rw [he,← hA']
    refine integral_mono_ae ((integrable_const _).sub (ha.integrable ρ))
      ((integrable_const _).add (hA.integrable ρ)) (hρ.mono fun τ hτ => ?_)
    exact (le_abs_self _).trans (hpair σ τ (fun x hx => congrFun hτ ⟨x,hx⟩) f hf hd)
  have hM : Test M B := reference_test hS hA
  have hM' : (∫ σ, likelihood S 0 σ * M σ ∂μ) = ∫ σ, Z σ * likelihood S 0 σ ∂μ :=
    (reference_average hS hA).trans (pinned_average hS hZ)
  have hA' : (∫ σ, likelihood S 0 σ * A σ ∂μ) = ∫ σ, Z σ * likelihood S 0 σ ∂μ := by
    simp only [mul_comm (likelihood S 0 _)]
    exact pinned_average hS hZ
  refine (integral_mono_ae ((hl.mul hgap).integrable μ)
    (((hl.mul hA).integrable μ).add ((hl.mul hM).integrable μ)) (hpoint.mono fun σ hσ => ?_)).trans_eq ?_
  · change _ ≤ likelihood S 0 σ * A σ + likelihood S 0 σ * M σ
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hσ (likelihood_pos S 0 σ).le
  · have h := integral_add ((hl.mul hA).integrable μ) ((hl.mul hM).integrable μ)
    refine h.trans ?_
    rw [hA',hM']
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
