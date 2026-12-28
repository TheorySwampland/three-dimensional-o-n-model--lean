module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Torque
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Integral
import Mathlib.Tactic

/-! Single-spin rotation of the total moment and of the exchange interaction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks

open Finset MeasureTheory Filter
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open QuantumFieldTheory.SpinField.Critical
open PhaseDiagram
open scoped InnerProductSpace Topology

open LayerBridge.Capacity (Changes turn generator hasDerivAt_turn)
open PhaseDiagram.Length (pole inner_pole)

variable {N : ℕ+} {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]
    {β h : ℝ} {p : Site →+ X} {c : Fin N}

def bond (u : (X → Spin N) → X → ℝ) (c : Fin N) (i j : X) (σ : X → Spin N) :=
  u σ i * (σ j).val c - u σ j * (σ i).val c

def flux (β : ℝ) (p : Site →+ X) (u : (X → Spin N) → X → ℝ) (c : Fin N) (i : X)
    (σ : X → Spin N) :=
  β * ∑ d : Fin 3, (bond u c i (i+step p d) σ - bond u c (i-step p d) i σ)

def rate (β : ℝ) (p : Site →+ X) (h : ℝ) (c : Fin N) (i : X) (σ : X → Spin N) :=
  flux β p Sign.axis c i σ - h * (σ i).val c

omit [AddCommGroup X] [Fintype X] [DecidableEq X] in
theorem continuous_bond {u : (X → Spin N) → X → ℝ} (hu : ∀ i, Continuous (fun σ => u σ i))
    (c : Fin N) (i j : X) : Continuous (bond u c i j) := by
  unfold bond
  fun_prop

omit [Fintype X] [DecidableEq X] in
theorem continuous_flux {u : (X → Spin N) → X → ℝ} (hu : ∀ i, Continuous (fun σ => u σ i))
    (c : Fin N) (i : X) : Continuous (flux β p u c i) :=
  (continuous_finsetSum _ fun _ _ =>
    (continuous_bond hu c _ _).sub (continuous_bond hu c _ _)).const_mul β

omit [Fintype X] [DecidableEq X] in
theorem continuous_rate (c : Fin N) (i : X) : Continuous (rate β p h c i) :=
  (continuous_flux (fun i => (continuous_apply i).comp Sign.continuous_axis) c i).sub
    (continuous_const.mul (by fun_prop))

theorem generator_inner (c : Fin N) (x y : SpinSpace N) :
    ⟪(generator 0 c).op x, y⟫_ℝ = x 0 * y c - x c * y 0 := by
  rw [generator, Infrared.planeGenerator_apply, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, inner_pole, inner_pole, inner_pole, inner_pole]

theorem changes_extensive (c : Fin N) (i : X) :
    Changes 0 c (Pi.single i 1) Radial.extensive (mark c i) := by
  intro t σ
  have hsum := HasDerivAt.fun_sum (u := univ) fun j _ =>
    hasDerivAt_turn 0 c (Pi.single i 1) t σ j
  have hd := ((hsum.const_smul (Fintype.card X : ℝ)⁻¹).norm_sq).const_mul (Fintype.card X : ℝ)
  refine hd.congr_deriv ?_
  simp only [Pi.smul_apply]
  generalize turn 0 c (Pi.single i 1) t σ = τ
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true,
    real_inner_smul_right]
  have hp : (Fintype.card X : ℝ) ≠ 0 := by positivity
  change (Fintype.card X : ℝ) * (2 * ((Fintype.card X : ℝ)⁻¹ *
    ⟪torusMean τ, (generator 0 c).op (τ i).val⟫_ℝ)) = _
  rw [real_inner_comm, generator_inner, mark]
  field_simp

omit [AddCommGroup X] [Fintype X] in
theorem changes_inner (c : Fin N) (i j k : X) :
    Changes 0 c (Pi.single i 1) (fun σ => ⟪(σ j).val, (σ k).val⟫_ℝ)
      (fun σ => ((Pi.single i 1 : X → ℝ) j - (Pi.single i 1 : X → ℝ) k) * bond Sign.axis c j k σ) := by
  intro t σ
  refine (HasDerivAt.inner ℝ (hasDerivAt_turn 0 c (Pi.single i 1) t σ j)
    (hasDerivAt_turn 0 c (Pi.single i 1) t σ k)).congr_deriv ?_
  rw [real_inner_smul_right, real_inner_smul_left, real_inner_comm ((generator 0 c).op _),
    generator_inner, generator_inner]
  unfold bond Sign.axis
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
