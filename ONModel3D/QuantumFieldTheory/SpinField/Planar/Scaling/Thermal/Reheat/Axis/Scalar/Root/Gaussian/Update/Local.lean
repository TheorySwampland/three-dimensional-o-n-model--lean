module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Mass

/-! The full Palm expectation is a continuous, centered local
reading. It can be projected in either ensemble. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

local notation "Ω" => SpinConfiguration 2

variable (N : Nets) (W : Grid.Window) (d : Length.Band)
    {ω : Sample} {i : Nets.Label} {S : Finset Nets.Label} {r : ℕ}

private theorem mean_local {Ξ : Type} [MeasurableSpace Ξ] {F : Ξ → Observable} {L H : ℝ} {p : ℕ}
    (π : Measure Ξ) [IsProbabilityMeasure π] (ρ : ℝ)
    (hm : Measurable (fun x : Ξ × Ω => F x.1 x.2))
    (h : ∀ ω, Estimate d r p L H (F ω)) :
    let Y := ρ • Mesh.Root.mean π F
    Continuous Y ∧ DependsOn Y (box r : Set Site) ∧ (∫ σ, Y σ ∂(XY.freeState d).toMeasure) = 0 := by
  intro Y
  refine ⟨?_,fun _ _ he => congrArg (fun x : ℝ => ρ • x)
    (mean_dependsOn (μ := π) (fun ω => (h ω).support) he),?_⟩
  · apply Continuous.const_smul
    refine continuous_of_dominated (F := fun σ ω => F ω σ)
      (bound := fun _ => L) (fun σ => ?_) (fun σ => .of_forall fun ω => ?_)
      (integrable_const _) (.of_forall fun ω => (h ω).continuous)
    · have he : Measurable (fun ω : Ξ => (ω,σ)) := measurable_id.prodMk measurable_const
      exact (hm.comp he).aestronglyMeasurable
    exact (Real.norm_eq_abs _).trans_le ((h ω).pointwise σ)
  have hi : Integrable (fun x : Ξ × Ω => F x.1 x.2)
      (π.prod (XY.freeState d).toMeasure) :=
    Integrable.of_bound hm.aestronglyMeasurable L (.of_forall fun x =>
      (Real.norm_eq_abs _).trans_le ((h x.1).pointwise x.2))
  simp only [Y,Mesh.Root.mean,Pi.smul_apply,smul_eq_mul]
  rw [integral_const_mul,← integral_prod_symm _ hi,integral_prod _ hi,
    integral_congr_ae (g := fun _ => 0) (.of_forall fun ω => (h ω).mean),integral_zero,mul_zero]

theorem restored_local (hc : N.Comparable) (c : Part) (b : Bool)
    (hr : 2 * N.reach ≤ r) (u : Site) :
    let Y := N.restored W (XY.freeState d) c b u
    Continuous Y ∧ DependsOn Y (box r : Set Site) ∧ (∫ σ, Y σ ∂(XY.freeState d).toMeasure) = 0 := by
  have hM : ∀ b, N.depth b ≤ max (N.depth true) (N.depth false) := by
    intro b
    cases b
    · exact le_max_right _ _
    · exact le_max_left _ _
  exact mean_local d (F := fun ω => N.changes W (XY.freeState d) c b ω u)
    (N.palmLaw b).toMeasure (N.intensity b) (N.measurable_changes W (XY.freeState d) c b u)
    (fun ω => uniform N W d hc le_rfl c b hr hM ω u)

theorem difference_local (hc : N.Comparable) (c : Part) (hr : 2 * N.reach ≤ r) (u : Site) :
    let Y := N.difference W (XY.freeState d) c u
    Continuous Y ∧ DependsOn Y (box r : Set Site) ∧ (∫ σ, Y σ ∂(XY.freeState d).toMeasure) = 0 := by
  obtain ⟨hx,hs,hz⟩ := restored_local N W d hc c true hr u
  obtain ⟨hy,ht,hw⟩ := restored_local N W d hc c false hr u
  refine ⟨hx.sub hy,fun _ _ he => congrArg₂ (· - ·) (hs he) (ht he),?_⟩
  simp only [Nets.difference,Pi.sub_apply]
  rw [integral_sub (hx.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hy.integrable_of_hasCompactSupport (.of_compactSpace _)),hz,hw,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update
