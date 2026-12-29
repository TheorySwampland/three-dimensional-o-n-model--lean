module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-! The cost of deleting one slot uses the first power of
the input weight, so every exponent below the volume dimension
gives convergence to zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Mask

open Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

theorem height_limit (W : ℝ) {Δ : ℝ} (hΔ : Δ < 3) :
    Tendsto (Noise.height W Δ) atTop (𝓝 0) := by
  have hw : Tendsto width atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ width m by unfold width; omega) tendsto_id
  have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr hΔ)).comp
    (tendsto_natCast_atTop_atTop.comp hw)).const_mul W
  rw [mul_zero] at ht
  refine ht.congr fun m => ?_
  have hp : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
  simp only [Function.comp_apply,Noise.height]
  rw [neg_sub,Real.rpow_sub hp,show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Mask
