module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Contract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Start every sweep at the zero state. Only the microscopic
source enters the first displacement. The same ball and geometric
increment bound work for every terminal mask. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C b D γ r a : ℝ} {M : ℕ}

variable {d : Data E U} {init : U → E} {step : ℕ → E → E} {mask : ℕ → Bool}
    {x y z : State E U} {ρ θ ε δ : ℝ}

local notation "σ" => slack b D γ
local notation "τ" => rate b D γ

structure Trial (M : ℕ) (C b D γ r a : ℝ) (d : Data E U)
    (init : U → E) (step : ℕ → E → E) : Prop where
  scale : Budget M C b D γ
  bounds : d.Bounds C b D γ
  regular : d.Local init step r (slack b D γ * rate b D γ / 2)
  room : 2*a ≤ r
  start : (1+C^2)*‖init 0‖ ≤ a/2

def Data.iter (d : Data E U) (init : U → E) (step : ℕ → E → E)
    (mask : ℕ → Bool) : ℕ → State E U
  | 0 => 0
  | n+1 => d.sweep init step mask (d.iter init step mask n)

namespace Trial
variable (h : Trial M C b D γ r a d init step)
include h

theorem size : 0 ≤ a := by
  have hn : 0 ≤ (1+C^2)*‖init 0‖ := by positivity
  linarith only [hn,h.start]

theorem first (mask : ℕ → Bool) : Close σ τ (a/2) (d.sweep init step mask 0) 0 := by
  have hs := h.scale.slack_pos
  have ht := h.scale.rate_pos
  have ha := h.size
  have hC := h.scale.nonneg
  have hz (j : ℕ) : d.feed init step 0 (j+1) = 0 := by
    rw [Data.feed,d.field_zero,h.regular.zero]
    change d.A j 0 + _ = _
    simp
  have hf : d.feed init step 0 0 = init 0 := by
    change init 0 - d.J 0 = _
    rw [map_zero,sub_zero]
  have hb : ‖d.adjust init step 0 0‖ ≤ C * ‖init 0‖ := by
    rw [Data.adjust,hf,show (0 : State E U).low 0 = 0 from rfl,zero_sub,norm_neg]
    exact ((d.Q 0).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (h.bounds.read _) (norm_nonneg _))
  have he (j : ℕ) : d.adjust init step 0 (j+1) = 0 := by
    rw [Data.adjust,hz,map_zero,sub_zero]
    rfl
  refine ⟨?_,fun j => ?_,fun j => ?_⟩
  · change ‖d.adjust init step 0 0 - 0‖ ≤ _
    rw [sub_zero]
    exact hb.trans ((mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (C-1)] : C ≤ 1+C^2)
      (norm_nonneg _)).trans h.start)
  · change ‖(if mask j then d.R j (d.adjust init step 0 (j+1)) else 0) - 0‖ ≤ _
    rw [he,map_zero,ite_self,sub_zero,norm_zero]
    positivity
  change ‖d.lift j (d.adjust init step 0 j) + d.feed init step 0 j - d.S j 0 - 0‖ ≤ _
  rw [map_zero,sub_zero,sub_zero]
  cases j with
  | zero =>
    rw [hf,pow_zero,mul_one]
    have hl := ((d.lift 0).le_opNorm _).trans
      (mul_le_mul (h.bounds.lift _) hb (norm_nonneg _) hC)
    exact (norm_add_le _ _).trans ((add_le_add hl le_rfl).trans
      (le_trans (le_of_eq (by ring)) h.start))
  | succ j =>
    rw [he,hz,map_zero,add_zero,norm_zero]
    positivity

theorem inside (hx : Close σ τ a x 0) (vx : d.Valid x) (mask : ℕ → Bool) :
    Close σ τ a (d.sweep init step mask x) 0 := by
  have hz : Close σ τ a (0 : State E U) 0 :=
    .refl h.scale.slack_pos.le h.scale.rate_pos.le h.size
  have hh := contract h.scale h.bounds h.regular h.room hx hz vx d.valid_zero hx mask
  exact (add_halves a) ▸ hh.add (h.first mask)


theorem iter (mask : ℕ → Bool) (n : ℕ) :
    Close σ τ a (d.iter init step mask n) 0 ∧ d.Valid (d.iter init step mask n) := by
  induction n with
  | zero => exact ⟨.refl h.scale.slack_pos.le h.scale.rate_pos.le h.size,d.valid_zero⟩
  | succ n ih => exact ⟨h.inside ih.1 ih.2 mask,d.valid_sweep _ _ _ _⟩

theorem increment (mask : ℕ → Bool) (n : ℕ) :
    Close σ τ (a/2/2^n) (d.iter init step mask n) (d.iter init step mask (n+1)) := by
  induction n with
  | zero => simpa only [Data.iter,pow_zero,div_one] using (h.first mask).symm
  | succ n ih =>
    rw [show a/2/2^(n+1) = a/2/2^n/2 by rw [pow_succ,← div_div]]
    exact contract h.scale h.bounds h.regular h.room (h.iter mask n).1 (h.iter mask (n+1)).1
      (h.iter mask n).2 (h.iter mask (n+1)).2 ih mask

end Trial
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
