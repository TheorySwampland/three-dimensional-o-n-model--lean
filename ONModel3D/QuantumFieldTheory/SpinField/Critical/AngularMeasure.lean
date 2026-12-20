module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PoissonMixture
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.LayerMixing

/-! The angular spectral measure of each finite transverse reading. Its
density satisfies the two directional comparisons, with no assumption
of absolute summability of the spin two-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Set Real StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)

structure AngularDensity (c : ℕ → ℝ) (g : ℝ → ℝ) : Prop where
  integrable : IntegrableOn g (Icc (-π) π)
  nonneg : ∀ x, 0 ≤ g x
  even : ∀ x, g (-x) = g x
  decreasing : AntitoneOn g (Ioc 0 π)
  weighted : MonotoneOn (fun x => x^2 * g x) (Ioc 0 π)
  coefficient : ∀ n : ℕ, (∫ θ in Icc (-π) π, g θ • (circleMap 0 1 θ)^n) = (c n : ℂ)

theorem angularDensity_of_hankel {c : ℕ → ℝ} (hc : HankelPositive c)
    (hb : ∃ C : ℝ, ∀ n, |c n| ≤ C) (ht : Filter.Tendsto c Filter.atTop (nhds 0)) :
    ∃ g, AngularDensity c g := by
  obtain ⟨ρ,hρ⟩ := hc.exists_hausdorff_measure hb
  have h0 : ρ.toMeasure {t | t.val = 1} = 0 :=
    moments_no_atom_one (by simp only [hρ]; exact ht)
  refine ⟨poissonMixture ρ.toMeasure,integrableOn_poissonMixture h0,
    poissonMixture_nonneg _,poissonMixture_even _,poissonMixture_decreasing h0,
    poissonMixture_weighted h0,fun n => ?_⟩
  rw [poissonMixture_mode h0,hρ]

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {I : Type} [Fintype I]

theorem angularDensity_of_layers (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) {v : Site} (hv : v ≠ 0) {u : I → Site} {c : I → ℝ}
    (h : HankelPositive (layerCorrelation ν v u c)) :
    ∃ g, AngularDensity (layerCorrelation ν v u c) g :=
  angularDensity_of_hankel h (layerCorrelation_bounded ν v u c)
    (layerCorrelation_tendsto_zero hr hs hv u c)

theorem axis_density (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (i : Fin 3) (u : I → Site) (hu : ∀ s, u s i = 0) (c : I → ℝ) :
    ∃ g, AngularDensity (layerCorrelation ν (Pi.single i 1) u c) g := by
  refine angularDensity_of_layers hr hs ?_ (axis_hankel hr hs i u hu c)
  intro h
  simpa using congrFun h i

theorem diagonal_density (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (i j : Fin 3) (hij : i ≠ j) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (u : I → Site) (hu : ∀ s, u s i + ε * u s j = 0) (c : I → ℝ) :
    ∃ g, AngularDensity (layerCorrelation ν (diagonalStep i j ε) u c) g := by
  refine angularDensity_of_layers hr hs ?_ (diagonal_hankel hr hs i j hij ε hε u hu c)
  intro h
  simpa [diagonalStep,hij] using congrFun h i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
