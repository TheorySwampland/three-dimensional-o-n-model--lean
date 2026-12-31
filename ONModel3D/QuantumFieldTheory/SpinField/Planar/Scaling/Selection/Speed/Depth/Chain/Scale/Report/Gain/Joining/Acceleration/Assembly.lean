module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Row
import Mathlib.Tactic.Ring

/-! Aggregate high-band remainders only on the kernel. The
low-band solution and the lifted bound are supplied by the
same constant distribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Finset

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C b D γ r a : ℝ} {M : ℕ}

variable {I : Type*} [Fintype I]

omit [NormedSpace ℝ E] in
theorem high_sum (hb : 0 < b) (hI : (Fintype.card I : ℝ) = b^3)
    (f : I → E) (x : E) (hf : ∀ i, ‖f i‖ ≤ C*(b^γ)⁻¹*‖x‖) :
    ‖∑ i, f i‖ ≤ C * b^(3-γ) * ‖x‖ := by
  have hs := (norm_sum_le _ _).trans (sum_le_sum (s := univ) fun i _ => hf i)
  rw [sum_const,card_univ,nsmul_eq_mul,hI] at hs
  refine hs.trans_eq ?_
  rw [Real.rpow_sub hb,show b^(3:ℝ) = b^3 by norm_cast]
  ring

theorem high_power {B ρ : ℝ} (hB : 0 < B) (hρ : ρ = B^γ) (n : ℕ) :
    (ρ⁻¹)^n = ((B^n)^γ)⁻¹ := by
  rw [hρ,inv_pow,← Real.rpow_mul_natCast hB.le,mul_comm γ,Real.rpow_natCast_mul hB.le]

theorem powers {B : ℝ} (hB : 1 < B) (hC : 1 ≤ C)
    (hD : (M:ℝ) + 4 ≤ D) (hγ : D < γ) :
    ∀ᶠ n : ℕ in atTop, Budget M C (B^n) D γ :=
  (tendsto_pow_atTop_atTop_of_one_lt hB).eventually (threshold hC hD hγ)

structure ArrayData (I : Type*) [Fintype I] (E U : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U] (C b D γ : ℝ) where
  Q : ℕ → E →L[ℝ] U
  S : ℕ → U →L[ℝ] E
  A : ℕ → E →L[ℝ] E
  J : U →L[ℝ] E
  read : ∀ j, ‖Q j‖ ≤ C
  insert : ∀ j, ‖S j‖ ≤ C
  menu : ‖J‖ ≤ C
  project : ∀ j x, Q j (S j x) = x
  start : ∀ x, Q 0 (J x) = x
  row : ∀ j, Row I C b D (Q (j+1)) (S j) (A j)
  residual : ∀ j x, Q j x = 0 → ∃ f : I → E,
    A j x = ∑ i, f i ∧ ∀ i, ‖f i‖ ≤ C*(b^γ)⁻¹*‖x‖

namespace ArrayData

variable (w : ArrayData I E U C b D γ)

def data : Data E U where
  Q := w.Q
  S := w.S
  A := w.A
  J := w.J
  R j := (w.row j).back
  project := w.project
  start := w.start
  right j := (w.row j).right

theorem bounds (hC : 1 ≤ C) (hb : 0 < b) : w.data.Bounds (C^2) b D γ := by
  have hc : C ≤ C^2 := by rw [sq]; exact le_mul_of_one_le_left (zero_le_one.trans hC) hC
  refine ⟨fun j => (w.read j).trans hc,fun j => (w.insert j).trans hc,?_,
    fun j => (w.row j).back_le hb,?_⟩
  · intro j
    cases j with
    | zero => exact w.menu.trans hc
    | succ j => exact (w.row j).lift_le hb
  intro j x hx
  obtain ⟨f,hf,he⟩ := w.residual j x hx
  change ‖w.A j x‖ ≤ _
  rw [hf]
  exact (high_sum hb (w.row j).card f x he).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Real.rpow_pos_of_pos hb _).le) (norm_nonneg _))

end ArrayData

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
