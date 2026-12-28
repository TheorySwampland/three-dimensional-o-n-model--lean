module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Factor
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Weak

/-! # Unbounded continuous tests under a scalar weak limit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open Filter
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open scoped Topology

variable {Ω : Type} {Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {ν : ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω'}
  {X Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {C : ℝ}

open StatisticalMechanics.Stiffness.Orbit

theorem weak_integral (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
    (hw : Tendsto (fun n => ν.map (X n)) atTop (𝓝 (μ.map Z)))
    {F : ℝ → ℝ} (hF : Continuous F)
    (hb : ∀ᶠ n in atTop, Integrable (fun ω => F (X n ω)^2) ν.toMeasure ∧
      (∫ ω, F (X n ω)^2 ∂ν.toMeasure) ≤ C) :
    Integrable (fun ω => F (Z ω)) μ.toMeasure ∧
      Tendsto (fun n => ∫ ω, F (X n ω) ∂ν.toMeasure) atTop
        (𝓝 (∫ ω, F (Z ω) ∂μ.toMeasure)) := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp hb
  let P (n : ℕ) := ν.map (X (n+k))
  have hw' : Tendsto P atTop (𝓝 (μ.map Z)) := hw.comp (tendsto_add_atTop_nat k)
  have ha (n : ℕ) : Integrable (fun x => F x ^ 2) (P n).toMeasure ∧
      (∫ x, F x ^ 2 ∂(P n).toMeasure) ≤ C := by
    have hm := (hX (n+k)).aemeasurable (μ := ν.toMeasure)
    have hF' : Continuous (fun x => F x ^ 2) := by fun_prop
    rw [show P n = ν.map (X (n+k)) by rfl, ProbabilityMeasure.toMeasure_map,
      integrable_map_measure hF'.aestronglyMeasurable hm,
      integral_map hm hF'.aestronglyMeasurable]
    exact hk _ (Nat.le_add_left _ _)
  have hi := integral_sq_le_of_tendsto hw' hF (fun n => (ha n).1) (fun n => (ha n).2)
  have ht := tendsto_integral_of_sq hw' hF (fun n => (ha n).1) (fun n => (ha n).2)
  constructor
  · exact (integrable_map_measure hF.aestronglyMeasurable hZ.aemeasurable).mp
      (integrable_of_sq hF hi.1)
  · rw [ProbabilityMeasure.toMeasure_map, integral_map hZ.aemeasurable
      hF.aestronglyMeasurable] at ht
    apply (tendsto_add_atTop_iff_nat k).mp
    refine ht.congr fun n => ?_
    exact integral_map (hX (n+k)).aemeasurable hF.aestronglyMeasurable

theorem weak_exp (hX : ∀ n, Bounded (X n)) (hZ : Measurable Z)
    (hw : Tendsto (fun n => ν.map (X n)) atTop (𝓝 (μ.map Z)))
    (hb : ∀ᶠ n in atTop, (∫ ω, Real.exp (2 * X n ω) ∂ν.toMeasure) ≤ C) :
    Integrable (fun ω => Real.exp (Z ω)) μ.toMeasure ∧
      Tendsto (fun n => ∫ ω, Real.exp (X n ω) ∂ν.toMeasure) atTop
        (𝓝 (∫ ω, Real.exp (Z ω) ∂μ.toMeasure)) := by
  refine weak_integral (C := C) (fun n => (hX n).meas) hZ hw Real.continuous_exp ?_
  filter_upwards [hb] with n hn
  refine ⟨((bounded_exp (hX n)).pow 2).integrable _, ?_⟩
  simpa only [two_mul, Real.exp_add, sq] using hn


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
