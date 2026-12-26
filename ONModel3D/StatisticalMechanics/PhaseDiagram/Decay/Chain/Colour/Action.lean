module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Span

/-! An individual contraction term before taking its expectation. It is linear
in both colours, for either type of target. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {L R : ℕ} {φ ψ : Space → ℝ} {v u : Fin N → ℂ} {S T : MatrixSpace N}

theorem leg_add (σ : SpinConfiguration N) :
    (Paint.leg (v + u) ψ).value i j ν L R σ =
      (Paint.leg v ψ).value i j ν L R σ + (Paint.leg u ψ).value i j ν L R σ := by
  simp only [Paint.value,Paint.spin,Paint.window,Paint.unit,Pi.add_apply,add_mul,Finset.sum_add_distrib,
    Finsupp.sum,mul_add,add_div]

theorem tensor_add (σ : SpinConfiguration N) :
    (Paint.tensor (S + T) ψ).value i j ν L R σ =
      (Paint.tensor S ψ).value i j ν L R σ + (Paint.tensor T ψ).value i j ν L R σ := by
  simp only [Paint.value,Paint.spin,Paint.window,Paint.unit,Matrix.add_apply,add_mul,
    Finset.sum_add_distrib,Finsupp.sum,mul_add,add_div]

theorem tensor_smul (z : ℂ) (σ : SpinConfiguration N) :
    (Paint.tensor (z • T) ψ).value i j ν L R σ =
      z * (Paint.tensor T ψ).value i j ν L R σ := by
  simp only [Paint.value,Paint.spin,Paint.window,Paint.unit,Matrix.smul_apply,smul_eq_mul,
    ← mul_div_assoc,Finsupp.sum,Finset.mul_sum]
  refine congrArg (· / _) (Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
  ring

def action (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L R : ℕ)
    (v : Fin N → ℂ) (φ : Space → ℝ) (d : Paint N) (σ : SpinConfiguration N) :=
  let t := d.contract (coefficient i j ν R) v φ
  t.1 * painted i j ν L R t.2 σ

theorem action_leg (σ : SpinConfiguration N) :
    action i j ν L R v φ (.leg u ψ) σ = (v ⬝ᵥ u) * (∫ x, ψ x * newton φ x : ℝ) := by
  simp [action,Paint.contract,painted]

theorem action_tensor (σ : SpinConfiguration N) :
    action i j ν L R v φ (.tensor T ψ) σ = (coefficient i j ν R : ℂ) *
      (Paint.leg (T.mulVec v) fun x => ψ x * newton φ x).value i j ν L R σ := by
  simp [action,Paint.contract,painted]

theorem action_add (d : Paint N) (σ : SpinConfiguration N) :
    action i j ν L R (v + u) φ d σ =
      action i j ν L R v φ d σ + action i j ν L R u φ d σ := by
  cases d
  · rw [action_leg,action_leg,action_leg,add_dotProduct,add_mul]
  · rw [action_tensor,action_tensor,action_tensor,Matrix.mulVec_add,leg_add,mul_add]

theorem action_smul (z : ℂ) (d : Paint N) (σ : SpinConfiguration N) :
    action i j ν L R (z • v) φ d σ = z * action i j ν L R v φ d σ := by
  cases d
  · rw [action_leg,action_leg,smul_dotProduct,smul_eq_mul,mul_assoc]
  · rw [action_tensor,action_tensor,Matrix.mulVec_smul,Selector.Colour.value_smul,mul_left_comm]

theorem action_leg_add {u' : Fin N → ℂ} (σ : SpinConfiguration N) :
    action i j ν L R v φ (.leg (u + u') ψ) σ =
      action i j ν L R v φ (.leg u ψ) σ + action i j ν L R v φ (.leg u' ψ) σ := by
  rw [action_leg,action_leg,action_leg,dotProduct_add,add_mul]

theorem action_leg_smul (z : ℂ) (σ : SpinConfiguration N) :
    action i j ν L R v φ (.leg (z • u) ψ) σ = z * action i j ν L R v φ (.leg u ψ) σ := by
  rw [action_leg,action_leg,dotProduct_smul,smul_eq_mul,mul_assoc]

theorem action_tensor_add (σ : SpinConfiguration N) :
    action i j ν L R v φ (.tensor (S+T) ψ) σ =
      action i j ν L R v φ (.tensor S ψ) σ + action i j ν L R v φ (.tensor T ψ) σ := by
  rw [action_tensor,action_tensor,action_tensor,Matrix.add_mulVec,leg_add,mul_add]

theorem action_tensor_smul (z : ℂ) (σ : SpinConfiguration N) :
    action i j ν L R v φ (.tensor (z • T) ψ) σ = z * action i j ν L R v φ (.tensor T ψ) σ := by
  rw [action_tensor,action_tensor,Matrix.smul_mulVec,Selector.Colour.value_smul,mul_left_comm]


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
