module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Claim
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Allocate a common positive rate before fixing the strong error requirement. Rescale the requested clipping threshold exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Request

open Critical Filter Finset Real Reference WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Relay.Layout (Placed domain)
open Recovery.Letter (Sensor Word)
open TreeJet (Model)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open scoped Classical Topology

variable {m N j C k d L : ℕ} {ε σ H M G : ℝ}

def gain (ε : ℝ) := min (ε/6) (1/2)

theorem gain_pos (hε : 0 < ε) : 0 < gain ε := by
  unfold gain
  positivity

theorem ratio_pos (hC : 1 ≤ C) : 0 < (C:ℝ) :=
  Nat.cast_pos.mpr hC

theorem loss (hC : 1 ≤ C) (hε : 0 < ε) (hσ : σ ∈ Set.Ioc (0:ℝ) (gain ε)) :
    σ/C ∈ Set.Ioo (0:ℝ) 1 ∧ σ/C ≤ gain ε/C ∧ gain ε/C ≤ 1 := by
  have h₁ := ratio_pos hC
  have hh : gain ε/C ≤ 1/2 := (div_le_self (gain_pos hε).le
    (Nat.one_le_cast.mpr hC)).trans (min_le_right ..)
  have h₂ := div_le_div_of_nonneg_right hσ.2 h₁.le
  exact ⟨⟨div_pos hσ.1 h₁,by linarith only [h₂,hh]⟩,h₂,by linarith only [hh]⟩

theorem exponent (hC : 1 ≤ C) (σ : ℝ) (j : ℕ) :
    σ/C*(↑(C*j):ℝ) = σ*j := by
  have h := ratio_pos hC
  rw [Nat.cast_mul]
  field_simp

theorem weak (hC : 1 ≤ C) (ε : ℝ) (j : ℕ) :
    exp (6*(gain ε/C)*(↑(C*j):ℝ)) ≤ exp (ε*j) := by
  rw [mul_assoc,exponent hC,exp_le_exp,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [show gain ε ≤ ε/6 from min_le_left ..])
    (Nat.cast_nonneg _)

theorem half (hC : 1 ≤ C) (ε : ℝ) (j : ℕ) :
    gain ε/2*j = gain ε/C/2*(↑(C*j):ℝ) := by
  rw [div_right_comm _ (C:ℝ),exponent hC]

theorem enough (C N : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ d, j^(4*N+8) ≤ d → 8*(C*j)^2 ≤ d := by
  filter_upwards [eventually_ge_atTop (8*C^2),eventually_ge_atTop 1] with j h hj d hd
  rw [mul_pow,← mul_assoc]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← pow_succ']
  exact (Nat.pow_le_pow_right hj (by omega : 2+1 ≤ 4*N+8)).trans hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Request
end
