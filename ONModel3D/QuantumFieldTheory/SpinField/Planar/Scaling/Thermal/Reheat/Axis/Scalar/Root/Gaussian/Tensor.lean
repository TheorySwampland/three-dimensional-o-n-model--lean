module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Observed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Project
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Cubic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The two cubic projections and internal Haar average produce
local scalar tests for each Cartesian entry of the stress tensor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed
open Stress.Fixed.Construction.Mesh
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

private theorem continuous_internal {X : Observable} (hX : Continuous X) :
    Continuous (internalAverage X) := by
  have h : Continuous (fun p : SpinConfiguration 2 × SpinGroup 2 =>
      X (rotateConfig (spinAction p.2) p.1)) :=
    hX.comp ((continuous_group_config 2).comp continuous_swap)
  change Continuous (fun σ : SpinConfiguration 2 =>
    ∫ g, X (rotateConfig (spinAction g) σ) ∂(uniformGroup 2).toMeasure)
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := (uniformGroup 2).toMeasure)
      h (isCompact_univ : IsCompact (Set.univ : Set (SpinGroup 2)))

private theorem lift_test {X : Observable} {R : ℕ}
    (hc : Continuous X) (hs : DependsOn X (box R : Set Site)) (p : Part) (i j : Fin 3) :
    Contact.ScalarTest (box R) (fun σ => Grid.lift p X σ i j) := by
  refine ⟨?_,?_,?_⟩
  · simp only [Grid.lift,cubicAverage,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
    refine continuous_const.mul (continuous_finsetSum _ fun π _ =>
      continuous_finsetSum _ fun s _ => ?_)
    have he : Continuous (fun σ : SpinConfiguration 2 =>
        σ ∘ signedPermutation π (Stress.direction ∘ s)) :=
      continuous_pi fun x => continuous_apply (signedPermutation π (Stress.direction ∘ s) x)
    exact ((continuous_internal hc).comp he).mul continuous_const
  · intro O σ
    have hX : IsCylinderProbe X := ⟨IsBoundedObservable.of_continuous hc,R,hs⟩
    exact congrArg (fun T : Stress.Tensor => T i j)
      (Grid.lift_invariant hX p O σ (rotateConfig O σ) (fun _ => rfl))
  · intro σ τ h
    simp only [Grid.lift,cubicAverage,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
    apply congrArg (projectCoefficient p * ·)
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun s _ => ?_
    exact congrArg (· * _) (internalAverage_dependsOn hs fun x hx =>
      h _ (signedPermutation_mem_box π s hx))

theorem tensor_test {X : Part → Observable} {R : ℕ}
    (hX : ∀ p, Continuous (X p) ∧ DependsOn (X p) (box R : Set Site)) (i j : Fin 3) :
    Contact.ScalarTest (box R) (fun σ => Grid.tensor X σ i j) := by
  have hd := lift_test (hX .diagonal).1 (hX .diagonal).2 .diagonal i j
  have hs := lift_test (hX .shear).1 (hX .shear).2 .shear i j
  exact ⟨hd.continuous.add hs.continuous,fun O σ =>
    congrArg₂ (· + ·) (hd.invariant O σ) (hs.invariant O σ),
    fun _ _ h => congrArg₂ (· + ·) (hd.support h) (hs.support h)⟩

theorem plan_test {P : Grid.Plan} {ν : Grid.Law} {a B D ℓ M K : ℝ} {r : ℕ}
    (h : P.Valid ν M a B D r) (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hK : 0 < K) (hℓ : 0 < ℓ) (hroot : ∀ ω p, Continuous (Grid.root ν M p (P.data ω)))
    (i j : Fin 3) : Contact.ScalarTest (box r) (fun σ => P.value ν ℓ M K σ i j) :=
  tensor_test (plan_entry h ha hB hM hK hℓ hroot) i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
