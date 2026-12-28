module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedPlan

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Definition

/-! # Measurability, support and centering before cubic projection -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open Mesh.Grid
open scoped ENNReal

variable {I : Type} [Fintype I] {T : Table I} {ν μ : Law} {r p : ℕ}
    {M a B L : ℝ} {w : Weight I}

variable {Ω : Type} [MeasurableSpace Ω] {D : Ω → Table I} {V : Ω → Weight I}

theorem measurable_raw (ν : Law) (ℓ K : ℝ) (π : ProbabilityMeasure Ω)
    (hP : MeasurablePlan M D) (hm : ∀ n i b, Measurable fun ω => V ω n i b) :
    Measurable (raw ν ℓ M K π D V) :=
  measurable_const.mul
    ((measurable_centered_with ν hP hm).stronglyMeasurable.integral_prod_left'
      (μ := π.toMeasure)).measurable

theorem root_dependsOn (h : Regular ν r a B T) (M : ℝ) (w : Weight I) :
    DependsOn (root ν M w T) (box r : Set Site) := by
  intro σ τ he
  refine integral_congr_ae (.of_forall fun ξ => congrArg (strain ν M w T) ?_)
  funext u
  exact congrArg (· + ξ u) (h.support u he)

theorem raw_dependsOn (h : ∀ ω, Regular ν r a B (D ω))
    (ℓ M K : ℝ) (π : ProbabilityMeasure Ω) (V : Ω → Weight I) :
    DependsOn (raw ν ℓ M K π D V) (box r : Set Site) := by
  intro σ τ he
  unfold raw
  congr 1
  apply integral_congr_ae
  filter_upwards with ω
  exact congrArg (· - ∫ x, root ν M (V ω) (D ω) x ∂ν.toMeasure)
    (root_dependsOn (h ω) M (V ω) he)

theorem integral_raw (ℓ K : ℝ) (π : ProbabilityMeasure Ω)
    (hP : MeasurablePlan M D) (hT : ∀ ω, Regular ν r a B (D ω))
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hw : ∀ ω, Bounded (D ω) M L (V ω)) (hm : ∀ n i b, Measurable fun ω => V ω n i b) :
    (∫ σ, raw ν ℓ M K π D V σ ∂ν.toMeasure) = 0 := by
  let F := fun ω => centered ν (root ν M (V ω) (D ω))
  have hi := (centered_joint π hP hT ha hB hM hL hw hm (p := 1) le_rfl
    (Or.inl rfl)).1.integrable (by norm_num)
  have hc (ω) : (∫ σ, F ω σ ∂ν.toMeasure) = 0 := by
    have hr := root_integrable (hT ω) ha hB hM hL (hw ω) (Or.inl rfl)
    simp only [F, centered]
    rw [integral_sub hr (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  unfold raw
  rw [integral_const_mul, ← integral_integral_swap (f := F) hi]
  simp only [hc, integral_zero, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
