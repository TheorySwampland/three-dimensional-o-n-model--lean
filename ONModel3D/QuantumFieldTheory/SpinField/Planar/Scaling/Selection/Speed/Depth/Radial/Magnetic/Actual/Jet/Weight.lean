module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Answer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The absolute sum of interpolation weights controls both the
primal and dual estimates. A single finite number suffices on the
closed unit ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Finset Reference
open Meet.Reading (Hilbert)
open Word.Arm (Sampling)
open Reverse (Cost)
open scoped Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (u : Sampling X n) (x : X)

def factor := (∑ i, |basis u i x|) + 1

def maximum (u : Sampling X n) := (∑ i, ‖u.restore (Pi.single i 1)‖) + 1

theorem factor_pos : 0 < factor u x := by unfold factor; positivity

theorem maximum_pos : 0 < maximum u := by unfold maximum; positivity

theorem factor_le (h : ‖x‖ ≤ 1) : factor u x ≤ maximum u := by
  unfold factor maximum
  refine add_le_add_left (sum_le_sum fun i _ => ?_) _
  rw [← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s k a : ℕ} {p : Letters A} {d B : ℝ}

theorem assemble_forward (hk : 1 ≤ k) (hd : 0 < d) (hB : 0 ≤ B)
    {Y : Fin u.n → Hilbert p} (h : ∀ i, Source.Bound p k d B (Y i)) :
    Source.Bound p k d (factor u x * B) (assemble u Y x) := by
  have h₀ := Source.Bound.sum hk hd (S := univ) fun i _ => (h i).scale (basis u i x)
  refine h₀.mono le_rfl le_rfl ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB

theorem assemble_backward (hB : 0 ≤ B)
    {F : Fin u.n → Reverse.Row A s} (h : ∀ i, Cost p k a B (F i)) :
    Cost p k a (factor u x * B) (assemble u F x) := by
  refine ⟨?_,fun N hN f => ?_⟩
  · simp only [assemble,LinearMap.sum_apply,LinearMap.smul_apply,fun i => (h i).zero,smul_zero,sum_const_zero]
  simp only [assemble,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun i => |basis u i x| * (B*(1+N)^a*Reverse.normAt p k f)) fun i _ => ?_).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((h i).bound N hN f) (abs_nonneg _)
  rw [← sum_mul,factor,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB)
      (by positivity)) (Reverse.normAt_nonneg _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
