module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Choice.Scale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The edge, seam and short-arm prices on the chosen polygon. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open UniqueCFT.Entropy.Sweep.Inner.Saturation (armSecant)
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse
open Front (mask mask_valid)

open Potential (opening)

variable {z A δ C F : ℝ} {j n : ℕ}

theorem short_price (z : ℝ) (j : ℕ) :
    length (opening z (2*j))/length (opening z j) * length (opening z (2*j)) ^ (-1/4:ℝ) =
      exp (-3*z/64) * opening z j ^ (1/32:ℝ) := by
  rw [length_ratio,doubled_length,rpow_def_of_pos (exp_pos _),log_exp,aperture_power,
    ← exp_add,← exp_add]
  congr 1
  ring

theorem Mesh.seam_price (h : Mesh z j n) (hz : z ≤ (j:ℝ)) :
    opening z j * (n:ℝ)^4 ≤ exp 4 * opening z j ^ (1/32:ℝ) := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h.upper 4)
    (show 0 ≤ opening z j from (exp_pos _).le)).trans ?_
  rw [aperture_power,opening,Window.aperture,← exp_natCast_mul,← exp_add,← exp_add,exp_le_exp]
  norm_num
  linarith only [hz,(Nat.cast_nonneg j : (0:ℝ) ≤ j)]

theorem Mesh.edge_price (h : Mesh z j n) (hC : 0 ≤ C) (hA : 1 ≤ A) (hδ : 0 ≤ δ) :
    let w := length (opening z (2*j))
    C * (A*(n:ℝ)^(1/4:ℝ) + δ*(1+log ((n:ℝ)*w))) * (1+log ((n:ℝ)*w)) / ((n:ℝ)*w) ≤
      C * (A+δ) * (exp (1/4 - 3*z/32) * opening z j ^ (1/32:ℝ)) := by
  let w := length (opening z (2*j))
  let L := 1+log ((n:ℝ)*w)
  let u := exp (7*(j:ℝ)/8 + 1/4)
  have hu : (n:ℝ)^(1/4:ℝ) ≤ u := by
    apply (rpow_le_rpow (Nat.cast_nonneg _) h.upper (by norm_num : (0:ℝ) ≤ 1/4)).trans
    rw [rpow_def_of_pos (exp_pos _),log_exp]
    exact exp_le_exp.mpr (by ring_nf; exact le_rfl)
  have hL : 0 ≤ L := add_nonneg zero_le_one (log_nonneg
    ((by norm_num : (1:ℝ) ≤ 1000).trans h.product))
  have hlu : L ≤ u := h.logarithm.trans (exp_le_exp.mpr (by linarith only [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]))
  have hA' := zero_le_one.trans hA
  have hp : A*(n:ℝ)^(1/4:ℝ) + δ*L ≤ (A+δ)*u := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hu hA') (mul_le_mul_of_nonneg_left hlu hδ)
  have hnw : 0 < (n:ℝ)*w := (by norm_num : (0:ℝ) < 1000).trans_le h.product
  apply (div_le_iff₀ hnw).mpr
  calc
    _ ≤ C * ((A+δ)*u) * exp ((j:ℝ)/8) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp hC) h.logarithm hL
        (mul_nonneg hC (mul_nonneg (add_nonneg hA' hδ) (exp_pos _).le))
    _ = C * (A+δ) * (exp (1/4 - 3*z/32) * opening z j ^ (1/32:ℝ)) *
        (exp (7*(j:ℝ)/2)*w) := by
      rw [aperture_power]
      unfold u w
      rw [doubled_length]
      simp only [mul_assoc,← exp_add]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h.lower h.width.1.le)
      (mul_nonneg (mul_nonneg hC (add_nonneg hA' hδ))
        (mul_nonneg (exp_pos _).le (rpow_nonneg (exp_pos _).le _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
