module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Shape.Powers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A logarithmic number of levels gives the required small power of the inverse distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Shape

open Filter Readout Stage
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical Topology

variable {K n i m M N B a b : ℕ} {j k : Fin (K^2+1)} {v : Parameters}
    {x : Grid K n} {g y u c d : ℝ}

open Real (log exp)
open Trace (Poly close_to_zero log_large)
open Recovery.Layer.Band.Tree (extent width_extent)

theorem jump (r : ℕ) (hr : 1 ≤ r) :
    ∃ C ≥ (1:ℝ), ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ k : ℕ,
      ((k+1:ℕ):ℝ) ≤ C*(1-log d) ∧
      d^(-(1/5000:ℝ)) ≤ width (extent r k) ∧ (width (extent r k):ℝ) ≤ d^(-(1/2500:ℝ)) := by
  let W := (width r:ℝ)
  have hW : 1 < W := by unfold W; exact_mod_cast (by unfold width; omega : 1 < width r)
  have hw := Real.log_pos hW
  let a := (5000*log W)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have he : a*log W = 1/5000 := by
    unfold a
    rw [mul_inv_rev,mul_comm (log W)⁻¹,one_div,mul_assoc,inv_mul_cancel₀ hw.ne',mul_one]
  refine ⟨a+2,by linarith only [ha],?_⟩
  filter_upwards [close_to_zero one_pos,close_to_zero (Real.exp_pos (-10000*log W))]
    with d hd hh
  have hl := log_large hd.1 hd.2.le
  have h₀ := Real.log_le_log hd.1 hh.2.le
  rw [Real.log_exp] at h₀
  let k := ⌈a*(-log d)⌉₊
  have hk : a*(-log d) ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : (k:ℝ) < a*(-log d)+1 :=
    Nat.ceil_lt_add_one (mul_nonneg ha.le (neg_nonneg.mpr (Real.log_nonpos hd.1.le hd.2.le)))
  have h₁ : a*(-log d)*log W = log d * (-(1/5000:ℝ)) := by
    rw [← he]
    ring
  have h₂ : log d * (-(1/5000:ℝ)) ≤ log W*((k+1:ℕ):ℝ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hk hw.le,h₁,hw]
  have h₃ : log W*((k+1:ℕ):ℝ) ≤ log d * (-(1/2500:ℝ)) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hk'.le hw.le,h₁,h₀]
  refine ⟨k,?_,?_,?_⟩
  · push_cast
    linarith only [hk',hl,ha]
  · have h := Real.exp_le_exp.mpr h₂
    rw [← Real.rpow_def_of_pos hd.1,← Real.rpow_def_of_pos (zero_lt_one.trans hW),
      Real.rpow_natCast] at h
    rwa [width_extent,Nat.cast_pow]
  have h := Real.exp_le_exp.mpr h₃
  rw [← Real.rpow_def_of_pos hd.1,← Real.rpow_def_of_pos (zero_lt_one.trans hW),
    Real.rpow_natCast] at h
  rwa [width_extent,Nat.cast_pow]

end Shape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
