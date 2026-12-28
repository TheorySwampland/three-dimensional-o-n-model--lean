module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.World
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.TV
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Animal.Endpoint

/-!
# Conditional variation at a fixed report

The explorer compares interior expectations with two exterior
conditions. Gibbs consistency converts this bound to the variation
of the joint law of the two requested spin patterns.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

open StatisticalMechanics.FixedCenter.Five
open Probe

variable {ν : Grid.Law} {I : Type} [Fintype I] {A B : Finset Site}
    {c : Site} {L n : ℕ} {S : I × Fin 2 → Observable} {hS : ∀ u, Measurable (S u)}
    {y : I × Fin 2 → ℝ} {W : Observable} {D : ℝ}

theorem gap_fixed (hν : IsGibbsState betaChi ν)
    (hA : A ⊆ region c L (core n)) (hB : Disjoint B (region c L (interior n)))
    (hl : ∀ u, Local L (S u))
    (a : Score (spins c L) (interior n) (conditional c L S hS y))
    (hW : Test W D) (hp : ∀ σ, 0 ≤ W σ)
    (hc : Covers (world c L S hS y hl a) (shell n) n W) :
    let μ := Heat.post ν.toMeasure (table S) 1 y
    Height.Endpoint.gap μ A B ≤
      2 * Real.exp (-(Probe.decay * n)) *
        ((shell n).card * Real.exp charge + 2 * ∫ σ, W σ ∂μ) := by
  let μ := Heat.post ν.toMeasure (table S) 1 y
  have : IsProbabilityMeasure μ :=
    Heat.probability_post _ (measurable_table hS) one_pos y
  let Λ := region c L (interior n)
  refine Height.Endpoint.gap_le_of_update (μ := μ) (K := conditioned S hS y Λ)
    (fun h => conditioned.gibbs S hS y hν Λ h) ?_ hW ?_
  · intro σ
    filter_upwards [conditioned.fixed S hS y Λ σ] with τ ht x hx
    exact ht x (Finset.disjoint_left.mp hB hx)
  · intro σ τ f hf hd
    exact (guard n).compare (world c L S hS y hl a) hW hp hc σ τ hf
      (uses_iff.mpr (hd.mono (Finset.coe_subset.mpr hA)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
