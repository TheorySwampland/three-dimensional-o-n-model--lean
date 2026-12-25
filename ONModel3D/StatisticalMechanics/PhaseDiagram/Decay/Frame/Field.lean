module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame.Step
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Symmetry

/-! The field form of the output P2. In infrared units all mixed moments of the smooth
magnetic windows converge along every scale to those of one massless Gaussian field,
whose coefficient is positive under quadratic growth of the susceptibility. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.Critical
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair fluctuation)
open Combine (Quadratic)
open Flat (mesh)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The unit in which the lattice field is the infrared fluctuation. -/
noncomputable def infraredUnit (a : Spacing) : Spacing :=
  ⟨(inverseMesh a).val ^ (-(5 : ℝ) / 2) / a.val ^ 3,
    div_pos (Real.rpow_pos_of_pos (inverseMesh a).property _) (pow_pos a.property 3)⟩

theorem latticeField_infrared (a : Spacing) (σ : SpinConfiguration N) :
    latticeField infraredUnit a σ = fluctuation 0 (inverseMesh a) σ := by
  have h₁ := (Real.rpow_pos_of_pos (inverseMesh a).property (-(5 : ℝ) / 2)).ne'
  rw [latticeField, infraredUnit, mul_div_cancel₀ _ (pow_ne_zero 3 a.property.ne'), div_self h₁,
    one_smul]

theorem field_limit (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hq : Quadratic ν) :
    ∃ A : ℝ, 0 < A ∧ ∃ μ : FieldLaw N,
      HasFieldLimit atTop (fun r => ν.map (fluctuation 0 r)) μ ∧
      (∀ f : SpinTest N, ProbabilityTheory.IsGaussian (μ.toMeasure.map fun ω => ω f)) ∧
      (∀ f : SpinTest N, ∫ ω, ω f ∂μ.toMeasure = 0) ∧
      ∀ (b : SpinSpace N) (u v : RealTest), ∫ ω, ω (OrderedPhase.directionTest b u) *
        ω (OrderedPhase.directionTest b v) ∂μ.toMeasure = ‖b‖ ^ 2 * (A * newtonPair u v) := by
  obtain ⟨hi, h₀, -⟩ := Flat.boundary_input hN h
  obtain ⟨B, μ, hB, hμ, hl, hA, -, -⟩ := exists_gaussian hN h hq
  have hm : Tendsto (fun n => inverseMesh (mesh n)) atTop atTop := by
    refine tendsto_Ioi_atTop.mpr ?_
    simp only [Flat.inverseMesh_mesh]
    exact tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hl₁ : HasFieldLimit atTop (fun n => ν.map
      (fluctuation (magnetization ν) (inverseMesh (mesh n)))) μ :=
    ⟨hl.1.comp hm, fun n f => ⟨(hl.2 n f).1, fun _ => (hl.2 n f).2.1 _, (hl.2 n f).2.2.comp hm⟩⟩
  have hl₂ : HasFieldLimit atTop (fun n => ν.map (latticeField infraredUnit (mesh n))) μ := by
    have he (n : ℕ) : latticeField (N := N) infraredUnit (mesh n) =
        fluctuation (magnetization ν) (inverseMesh (mesh n)) :=
      funext fun σ => by rw [h₀, latticeField_infrared]
    simpa only [he] using hl₁
  refine ⟨_, hA, μ, by rwa [h₀] at hl, hμ.gaussian, hμ.centered, fun b u v => ?_⟩
  rw [Flat.pair_direction hi.symmetric hl₂ 0 b u v]
  exact congrArg _ (hB.limit hm hl₁ _ _ u v)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame
