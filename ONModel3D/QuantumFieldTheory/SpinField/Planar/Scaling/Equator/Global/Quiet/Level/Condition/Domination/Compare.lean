module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Exterior.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Deletion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Approximation

/-! A local comparison on continuous true-spin tests passes with
the same constant to all nonnegative readings of spins and white
reports in the same region, including unbounded readings. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Domination

open MeasureTheory StatisticalMechanics
open LayerBridge.Exterior (read continuous_read)
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.WallGate (bounded_comparison)
open Equator.Window.Ramp
open Budget.Trial.Relay.Collar (Dominates)
open White (Sample On Tag noise)
open scoped ENNReal

variable {μ ν : Channel.State} {V : Finset Site} {C X : ℝ} {D : Finset Tag}

theorem marginal (hc : 0 ≤ C) (h : Dominates μ ν V C) :
    μ.toMeasure.map (read V) ≤ ENNReal.ofReal C • ν.toMeasure.map (read V) := by
  have hf := (continuous_read (N := 2) V).measurable
  refine Measure.le_iff.mpr fun A hA => ?_
  let F : SpinConfiguration 2 → ℝ := (read V ⁻¹' A).indicator 1
  have hF : IsBoundedObservable F := by
    refine ⟨measurable_one.indicator (hf hA),1,fun σ => ?_⟩
    simp only [F,Set.indicator]
    split <;> simp
  have hd : DependsOn F (V : Set Site) := by
    intro σ τ he
    have hst : read V σ = read V τ := funext fun i => he i.val i.property
    exact congrArg (A.indicator (1 : Pattern 2 V → ℝ)) hst
  have hu := bounded_comparison μ (fun _ : Unit => ν) (fun _ => (V : Set Site)) (C := C)
    (fun G hG hp hg => by simpa only [Fintype.prod_unique] using h (G ()) (hG ()) (hp ()) (hg ()))
    (fun _ => F) (fun _ => hF) (fun _ => hd)
  have hp (σ) : |F σ| = F σ := abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) σ)
  simp only [Fintype.prod_unique,hp] at hu
  simp only [F,integral_indicator_one (hf hA)] at hu
  rw [Measure.map_apply hf hA,smul_apply,smul_eq_mul,Measure.map_apply hf hA]
  have ht := ENNReal.ofReal_le_ofReal hu
  rwa [ENNReal.ofReal_mul hc,ofReal_measureReal,ofReal_measureReal] at ht

theorem record_lintegral (hc : 0 ≤ C) (h : Dominates μ ν V C) (X : ℝ)
    (hd : ∀ j ∈ D, j.1 ∈ V) {F : Sample → ℝ≥0∞} (hf : Measurable F) (ho : On V D F) :
    (∫⁻ p, F p ∂White.law μ X) ≤ ENNReal.ofReal C * ∫⁻ p, F p ∂White.law ν X := by
  have hp := Measure.prod_mono (marginal hc h) (le_refl noise)
  rw [Measure.prod_smul_left] at hp
  rw [Change.local_lintegral μ X hd hf ho,Change.local_lintegral ν X hd hf ho]
  refine (lintegral_mono' hp (le_refl (fun p => F (Change.localRecord X V p)))).trans_eq ?_
  rw [lintegral_smul_measure,smul_eq_mul]

theorem record_integral (hc : 0 ≤ C) (h : Dominates μ ν V C)
    (hd : ∀ j ∈ D, j.1 ∈ V) {F : Sample → ℝ} (hf : Measurable F) (ho : On V D F)
    (hn : ∀ p, 0 ≤ F p) (hi : Integrable F (White.law ν X)) :
    Integrable F (White.law μ X) ∧
      (∫ p, F p ∂White.law μ X) ≤ C * ∫ p, F p ∂White.law ν X := by
  have he := record_lintegral hc h X hd hf.ennreal_ofReal
    (fun p q ht hw => congrArg ENNReal.ofReal (ho p q ht hw))
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),← ENNReal.ofReal_mul hc] at he
  have hs : AEStronglyMeasurable F (White.law μ X) := hf.aestronglyMeasurable
  have hp : 0 ≤ᵐ[White.law μ X] F := ae_of_all _ hn
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hs hp).mp (he.trans_lt ENNReal.ofReal_lt_top).ne,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp hs]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc (integral_nonneg hn)) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Domination
end
