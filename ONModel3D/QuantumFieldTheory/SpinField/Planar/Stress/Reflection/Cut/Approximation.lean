module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Family
import all ONModel3D.StatisticalMechanics.LayerBridge.Patch.Approximate
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bounded Borel observables of local and exterior spins

Approximating in one joint reference probability gives the same sequence
for the full measure and the corresponding cut measure. Resetting the
unobserved coordinates first keeps all support restrictions exact.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

open scoped ENNReal
open Classical in
def reset (S : Set Site) (σ : SpinConfiguration 2) : SpinConfiguration 2 :=
  fun x => if x ∈ S then σ x else exterior 0 x

theorem reset_continuous (S : Set Site) : Continuous (reset S) := by
  classical
  refine continuous_pi fun x => ?_
  by_cases hx : x ∈ S
  · simp only [reset, ite_eq_left hx]
    exact continuous_apply x
  · simp only [reset, ite_eq_right hx]
    exact continuous_const

theorem reset_depends (S : Set Site) : DependsOn (reset S) S := by
  classical
  intro σ τ h
  funext x
  by_cases hx : x ∈ S <;> simp [reset, hx, h]

theorem approx (μ ν : ProbabilityMeasure (SpinConfiguration 2))
    {S : Set Site} {F : Observable} (hm : IsBoundedObservable F) (hd : DependsOn F S) :
    ∃ (R : ℝ) (g : ℕ → Observable), (∀ k, Continuous (g k)) ∧
      (∀ k, DependsOn (g k) S) ∧ (∀ k x, |g k x| ≤ R) ∧
      (∀ᵐ x ∂μ.toMeasure, Tendsto (fun k => g k x) atTop (𝓝 (F x))) ∧
      (∀ᵐ x ∂ν.toMeasure, Tendsto (fun k => g k x) atTop (𝓝 (F x))) := by
  classical
  obtain ⟨R, hR⟩ := hm.2
  have hp := (abs_nonneg _).trans (hR (exterior 0))
  let ρ := (2 : ℝ≥0∞)⁻¹ • (μ.toMeasure + ν.toMeasure)
  have hρ : IsProbabilityMeasure ρ := by
    constructor
    simp [ρ, smul_apply, ENNReal.inv_two_add_inv_two]
  have : IsProbabilityMeasure (ρ.map (reset S)) :=
    (Measure.isProbabilityMeasure_map_iff (reset_continuous S).measurable.aemeasurable).mpr hρ
  obtain ⟨G, hG, hlim⟩ := Patch.exists_continuous_bounded_approx (ρ.map (reset S))
    hm.1 hp (Eventually.of_forall hR)
  have he (x : SpinConfiguration 2) : F (reset S x) = F x :=
    hd fun y hy => by simp [reset, hy]
  have ha := ae_of_ae_map (reset_continuous S).measurable.aemeasurable hlim
  simp only [ρ, Measure.ae_ennreal_smul_measure_eq (by norm_num :
    (2 : ℝ≥0∞)⁻¹ ≠ 0), ae_add_measure_iff, he] at ha
  exact ⟨R, fun k x => G k (reset S x), fun k => (G k).continuous.comp (reset_continuous S),
    fun k _ _ h => congrArg (G k) (reset_depends S h), fun k x => hG k (reset S x), ha⟩

/-- Promote the joint inequality with one independent comparator per
observation. The observed sets need not be finite. -/
theorem bounded_comparison {K : Type} [Fintype K]
    (μ : ProbabilityMeasure (SpinConfiguration 2))
    (ν : K → ProbabilityMeasure (SpinConfiguration 2)) (S : K → Set Site) {C : ℝ}
    (h : ∀ F : K → Observable, (∀ i, Continuous (F i)) → (∀ i σ, 0 ≤ F i σ) →
      (∀ i, DependsOn (F i) (S i)) →
      (∫ σ, ∏ i, F i σ ∂μ.toMeasure) ≤ C * ∏ i, ∫ σ, F i σ ∂(ν i).toMeasure)
    (X : K → Observable) (hX : ∀ i, IsBoundedObservable (X i))
    (hd : ∀ i, DependsOn (X i) (S i)) :
    (∫ σ, ∏ i, |X i σ| ∂μ.toMeasure) ≤ C * ∏ i, ∫ σ, |X i σ| ∂(ν i).toMeasure := by
  choose R g hc hloc hb hμ hν using fun i => approx μ (ν i) (hX i) (hd i)
  have hu (i : K) : Tendsto (fun k => ∫ σ, |g i k σ| ∂(ν i).toMeasure) atTop
      (𝓝 (∫ σ, |X i σ| ∂(ν i).toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => R i)
      (fun k => (hc i k).abs.aestronglyMeasurable) (integrable_const _) ?_ ?_
    · exact fun k => Eventually.of_forall fun σ => by
        simpa only [Real.norm_eq_abs, abs_abs] using hb i k σ
    · exact (hν i).mono fun _ hσ => hσ.abs
  have hv : Tendsto (fun k => ∫ σ, ∏ i, |g i k σ| ∂μ.toMeasure) atTop
      (𝓝 (∫ σ, ∏ i, |X i σ| ∂μ.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ∏ i, R i)
      (fun k => (continuous_finsetProd _ fun i _ => (hc i k).abs).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · refine fun k => Eventually.of_forall fun σ => ?_
      simp only [Real.norm_eq_abs, Finset.abs_prod, abs_abs]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hb i k σ)
    · filter_upwards [ae_all_iff.mpr hμ] with σ hσ
      exact tendsto_finsetProd _ fun i _ => (hσ i).abs
  refine le_of_tendsto_of_tendsto hv ((tendsto_finsetProd Finset.univ fun i _ => hu i).const_mul C)
    (Eventually.of_forall fun k => ?_)
  exact h (fun i σ => |g i k σ|) (fun i => (hc i k).abs)
    (fun _ _ => abs_nonneg _) (fun i _ _ he => congrArg abs (hloc i k he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate
end
