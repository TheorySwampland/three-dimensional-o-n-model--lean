module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Column.Bottom
public import UniqueCFT.Entropy.Inner.Far.Size
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Collect the two column prices directly at the one-eighth power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep



variable {S : Finset Sweep.Site → ℝ} {M β : ℝ}

open UniqueCFT.Entropy.Sweep.Inner.Far
open UniqueCFT.Entropy.Sweep.Inner.Far.Column (Valid)
open Window.Pulse

variable {g : UniqueCFT.Entropy.Sweep.Inner.Far.Column} {A C D b X Y : ℝ}

private theorem reach_estimate (hb : b ∈ Ioc 0 1) :
    1 ≤ reach b ∧ b * (reach b)^2 ≤ b^(1/4:ℝ) := by
  have he : b * (reach b)^2 = b^(1/3:ℝ) := by
    unfold reach
    rw [sq, ← rpow_add hb.1]
    simpa only [rpow_one, show (1:ℝ)+(-(1/3)+ -(1/3)) = 1/3 by norm_num] using
      (rpow_add hb.1 1 (-(1/3)+ -(1/3):ℝ)).symm
  rw [he]
  exact ⟨one_le_rpow_of_pos_of_le_one_of_nonpos hb.1 hb.2 (by norm_num),
    rpow_le_rpow_of_exponent_ge hb.1 hb.2 (by norm_num)⟩

private theorem depth_ratio (h : g.Valid) :
    g.b * g.N / g.ρ = 10000 * g.b^(1/4:ℝ) := by
  have he : g.b^(1/4:ℝ) * g.b^(3/4:ℝ) = g.b := by
    rw [← rpow_add h.edge.1,show (1:ℝ)/4+3/4=1 by norm_num,rpow_one]
  rw [div_eq_iff h.depth_pos.ne',h.depth_eq]
  linarith only [congrArg (fun a => a*g.N) he]

theorem collect (h : g.Valid) (hc : 0 ≤ C) (hd : 0 ≤ D) (ha : 1 ≤ A)
    (hx : X ≤ 3 * (g.b^(-(1/8):ℝ) * A)) (hy : Y ≤ reach g.b * A) :
    2*g.b * (2/g.ρ * (g.N * (C*X) + D * g.ρ * (reach g.b)^2) + Y) ≤
      (120000*C + 4*D + 2) * A * g.b^(1/8:ℝ) := by
  have hb : g.b ∈ Ioc 0 1 := ⟨h.edge.1,h.b_small⟩
  have hr := h.depth_pos
  have he : 2*g.b * (2/g.ρ * (g.N * (C*X) + D * g.ρ * (reach g.b)^2) + Y) =
      4*C*(g.b*g.N/g.ρ)*X + 4*D*(g.b*(reach g.b)^2) + 2*g.b*Y := by
    field_simp
    ring
  rw [he, depth_ratio h]
  have href := reach_estimate hb
  have hu := rpow_nonneg hb.1.le (1/4:ℝ)
  have h₁ := mul_le_mul_of_nonneg_left hx (show 0 ≤ C * g.b^(1/4:ℝ) from mul_nonneg hc hu)
  have hp : g.b^(1/4:ℝ) * g.b^(-(1/8):ℝ) = g.b ^(1/8:ℝ) := by
    rw [← rpow_add hb.1,show (1:ℝ)/4 + -(1/8) = 1/8 by norm_num]
  have hp' := congrArg (fun a => C * a * A) hp
  have hv : g.b^(1/4:ℝ) ≤ g.b^(1/8:ℝ) :=
    rpow_le_rpow_of_exponent_ge hb.1 hb.2 (by norm_num)
  have hz := zero_le_one.trans ha
  have h₂ := mul_le_mul_of_nonneg_left
    ((href.2.trans hv).trans (le_mul_of_one_le_right (hu.trans hv) ha)) hd
  have h₃ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (le_self_pow₀ href.1 (by norm_num : (2:ℕ) ≠ 0)) hb.1.le).trans
      (href.2.trans hv)) hz
  linarith only [h₁,h₂,h₃,hp',mul_le_mul_of_nonneg_left hy hb.1.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end
