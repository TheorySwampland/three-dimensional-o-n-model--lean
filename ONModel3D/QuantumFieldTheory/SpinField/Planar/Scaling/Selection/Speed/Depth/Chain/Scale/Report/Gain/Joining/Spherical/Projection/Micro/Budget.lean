module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Charge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Pay for the exponential dependence on the change of aperture by a fixed
increase in the cost per magnetic leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro

open Network Network.Flow Letter.Period.Magnetic
open Slot (Local Mass point)
open Critical (Spacing)
open Filter Finset Real
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {u s Δ : ℝ}

def headroom (B Δ C K ε : ℝ) := exp ((Δ+1)*log B + ε*K)*C

def height (B : ℝ) (x : Family) := (x.1 : ℝ) * log B

theorem height_measurable (B : ℝ) : Measurable (height B) :=
  ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_length).mul_const _

theorem height_exp {B : ℝ} (hB : 0 < B) (δ : ℝ) (w : Family) :
    exp (δ * height B w) = (B^δ)^w.1 := by
  rw [Real.rpow_def_of_pos hB,← Real.exp_natCast_mul,height]
  congr 1
  ring

theorem paid {B C K ε Δ : ℝ} (he : 0 ≤ ε) (hC : 0 < C)
    {D : Spacing} (hD : D.val = headroom B Δ C K ε)
    {w v : Family} (hp : Plain w) (hv : v.1 = w.1)
    (hk : Slot.size F v ≤ Slot.size F w + w.1 * K) :
    |exp (Δ * height B w) * tariff F C ε v / Slot.price (charge F D) ε w| *
      exp (height B w) ≤ 1 := by
  have ht : 0 < tariff F C ε v := mul_pos (pow_pos hC _) (exp_pos _)
  have h₀ := Slot.price_pos (charge F D) ε w
  rw [abs_of_pos (div_pos (mul_pos (exp_pos _) ht) h₀),div_mul_eq_mul_div,
    div_le_iff₀ h₀,one_mul]
  have hc : count w.2 = 0 := sum_eq_zero fun i _ => hp i
  rw [tariff,hv,Slot.price,hc,pow_zero,mul_one]
  change _ ≤ D.val^w.1 * exp (ε * Slot.size F w)
  rw [hD,headroom,mul_pow,← exp_natCast_mul]
  conv_lhs => rw [mul_left_comm,← exp_add, mul_assoc,← exp_add]
  rw [mul_comm (exp _) (C^w.1),mul_assoc,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (pow_nonneg hC.le _)
  unfold height
  linarith only [mul_le_mul_of_nonneg_left hk he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
