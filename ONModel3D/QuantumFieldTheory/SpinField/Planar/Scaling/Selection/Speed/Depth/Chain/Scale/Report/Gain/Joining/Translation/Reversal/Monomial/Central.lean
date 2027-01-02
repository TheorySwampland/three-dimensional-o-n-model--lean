module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Central

/-! The whole region needed to compare two marked tables lies in both price cones, including at sparse depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Filter Metric
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Acceleration.Order (cone)
open scoped Classical Topology
variable {m N l D₀ : ℕ} {C r σ : ℝ}
    {A : Type} [MeasurableSpace A] {T : ℕ → Tilt A} {v : A → ℂ → ℂ}

theorem central_cone (hl : N ≤ l) {x : Site}
    (hx : ‖x‖ ≤ Packet.central m N 1) : x ∈ cone m l 0 0 := by
  have hw : 1 ≤ (width m:ℝ) := by exact_mod_cast width_pos m
  simp only [cone,Set.mem_ofPred_eq,pow_zero,one_mul,Nat.cast_zero,zero_add,mul_one]
  rw [Packet.central] at hx
  exact hx.trans ((sub_le_self _ (Nat.cast_nonneg _)).trans
    ((pow_le_pow_right₀ hw (show N/2-1 ≤ l/2 by omega)).trans
      (le_mul_of_one_le_left (by positivity) one_le_two)))

theorem cone_scale (hl : N ≤ l) : cone m N 0 0 ⊆ cone m l 0 0 := by
  intro x hx
  have hw : 1 ≤ (width m:ℝ) := by exact_mod_cast width_pos m
  simp only [cone,Set.mem_ofPred_eq,pow_zero,one_mul,Nat.cast_zero,zero_add,mul_one] at hx ⊢
  exact hx.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hw (Nat.div_le_div_right hl)) zero_le_two)

theorem early_bound (hc : 0 ≤ C) (hn : 8 ≤ N) (hl : N ≤ l) :
    C / (2:ℝ)^(l/4) ≤ C * Real.exp (-(Real.log 2/8)*N) := by
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ((Acceleration.Order.quarter_price l (hn.trans hl)).trans ?_) hc
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hl)
    (neg_nonpos.mpr (div_nonneg (Real.log_pos one_lt_two).le (by norm_num))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
