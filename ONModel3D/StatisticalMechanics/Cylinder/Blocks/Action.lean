module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Rotation
import Mathlib.Tactic

/-! The derivative of the torus action is a local flux minus the field torque. -/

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

theorem incidence (i d : X) (G : X → ℝ) :
    (∑ j, ((Pi.single i 1 : X → ℝ) j - (Pi.single i 1 : X → ℝ) (j+d)) * G j) =
      G i - G (i-d) := by
  simp only [Pi.single_apply, ← eq_sub_iff_add_eq, sub_mul, ite_mul, one_mul, zero_mul,
    sum_sub_distrib, Fintype.sum_ite_eq']

theorem changes_energy (β : ℝ) (p : Site →+ X) (c : Fin N) (i : X) :
    Changes 0 c (Pi.single i 1) (fun σ => β * torusEnergy p σ)
      (flux β p Sign.axis c i) := by
  intro t σ
  have hd := HasDerivAt.fun_sum (u := univ) fun j _ =>
    HasDerivAt.fun_sum (u := univ) fun d _ => changes_inner c i j (j+step p d) t σ
  refine (hd.const_mul β).congr_deriv ?_
  rw [sum_comm, flux]
  exact congrArg (β * ·) (sum_congr rfl fun d _ => incidence i (step p d)
    (fun j => bond Sign.axis c j (j+step p d) (turn 0 c (Pi.single i 1) t σ)) |>.trans
      (by rw [sub_add_cancel]))

omit [AddCommGroup X] in
theorem changes_total (hc : c ≠ 0) (i : X) :
    Changes 0 c (Pi.single i 1) (fun σ => ∑ j, (σ j).val 0) (fun σ => -(σ i).val c) := by
  intro t σ
  have hh := LayerBridge.Capacity.changes_transverse hc.symm (Pi.single i 1) (fun _ => 1)
  simpa only [LeeYang.projection, Pi.single_apply, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']
    using hh t σ

theorem changes_action (β : ℝ) (p : Site →+ X) (h : ℝ) (hc : c ≠ 0) (i : X) :
    Changes 0 c (Pi.single i 1) (Sign.action β p h) (rate β p h c i) := by
  intro t σ
  refine ((changes_energy β p c i t σ).fun_add ((changes_total hc i t σ).const_mul h)).congr_deriv ?_
  rw [mul_neg, ← sub_eq_add_neg]
  rfl

theorem parts (β : ℝ) (p : Site →+ X) (h : ℝ) (hc : c ≠ 0) (i : X)
    {F G : (X → Spin N) → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hD : Changes 0 c (Pi.single i 1) F G) :
    (∫ σ, G σ ∂Ghost.law N β p h) =
      -(∫ σ, F σ * rate β p h c i σ ∂Ghost.law N β p h) := by
  rw [Ghost.law, Sign.integral_action_eq, Sign.integral_action_eq]
  exact LayerBridge.Capacity.variation Sign.continuous_action (continuous_rate c i)
    hF hG (changes_action β p h hc i) hD

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
