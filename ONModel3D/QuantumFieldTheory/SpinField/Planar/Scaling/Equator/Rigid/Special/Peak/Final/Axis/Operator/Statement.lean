module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Axis.Recover
public import Mathlib.Analysis.Normed.Operator.Basic

/-! A weakly continuous response admits the scalar ramp identity on every fixed Banach vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Axis.Operator

open QFTInfra.Foundation (Point)
open MeasureTheory Set Metric Filter
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : Fin 7 → Point 2 → X →L[ℝ] ℝ} {K : Point 2 → X} {A : ℝ}

structure Kernel (K : Point 2 → X) : Prop where
  continuous : Continuous K
  support : ∀ x, 1 < ‖x‖ → K x = 0

structure Response (R : Fin 7 → Point 2 → X →L[ℝ] ℝ) : Prop where
  support : ∀ n x, 1 < ‖x‖ → R n x = 0
  continuous : ∀ n g, Continuous (fun x => R n x g)
  bound : ∃ M : ℝ, ∀ n x, ‖R n x‖ ≤ M
  step : ∀ (n : Fin 6) (x : Point 2) (g : X), HasDerivAt
    (fun t => R n.castSucc (line x (direction n) t) g) (R n.succ x g) 0

def Estimate (R : Fin 7 → Point 2 → X →L[ℝ] ℝ) (K : Point 2 → X) (A : ℝ) :=
  ∀ z : Point 2, ‖z‖ ≤ 1 → |R 6 z (∫ x, ramp x z • K x)| ≤ A

theorem Response.scalar (h : Response R) (g : X) :
    Axis.Response 0 (fun n x _ => R n x g) := by
  obtain ⟨M,hm⟩ := h.bound
  refine ⟨fun n => (h.continuous n g).measurable.comp
    (show Measurable (fun p : Point 2 × Point 2 => p.1) from measurable_fst),
    fun n x _ hx => ?_,fun n _ => h.continuous n g,
    ⟨fun _ => M*‖g‖,integrable_zero_measure,?_⟩,fun n x _ => h.step n x g⟩
  · rw [h.support n x hx]
    rfl
  intro n x _
  rw [← Real.norm_eq_abs]
  exact ((R n x).le_opNorm g).trans (mul_le_mul_of_nonneg_right (hm n x) (norm_nonneg g))

theorem Response.recover (h : Response R) (x : Point 2) (g : X) :
    (∫ z, ramp x z * R 6 z g) = R 0 x g := (h.scalar g).recover x 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Axis.Operator
end
