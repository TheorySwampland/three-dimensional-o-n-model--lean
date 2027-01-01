module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Shell.Power
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Near the center the dilation remains between one and two.
This gives a fixed positive field throughout the screening ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Shell

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut cut_one)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window quadratic_lower scalePrice)
open Source.Motion (D Q D_pos Q_nonneg quadratic_norm)
open Source (quadratic quadratic_nonneg)
open scoped Topology

variable {x y : Point 2} {F : Frame} {w : Window} {n : ℕ}
    {σ L m M a b v d q l K H C r B : ℝ}

def floor (B : ℝ) := ((2:ℝ)^3)⁻¹ * B⁻¹

theorem floor_pos (hB : 1 ≤ B) : 0 < floor B :=
  mul_pos (by norm_num) (inv_pos.mpr (zero_lt_one.trans_le hB))

theorem ball (hσ : 0 < σ) (hL : σ*L^2 ≤ 1) (hy : ‖y‖ ≤ L) :
    D σ y ∈ Icc (1:ℝ) 2 := by
  refine ⟨le_add_of_nonneg_right (Q_nonneg hσ.le _),?_⟩
  have hi := mul_le_mul_of_nonneg_left ((quadratic_norm y).trans
    (pow_le_pow_left₀ (norm_nonneg y) hy 2)) hσ.le
  unfold D Q
  linarith only [hi,hL]

theorem lower (hB : scalePrice F.ν B) (hσ : 0 < σ) (hL : σ*L^2 ≤ 1)
    (hw : L ≤ w.f) (h₀ : 1 ≤ L) (hy : ‖y‖ ≤ L) :
    floor B ≤ Single.field F w 0 σ 0 y := by
  have hd := ball hσ hL hy
  have hp := zero_lt_one.trans_le hd.1
  have hu : Single.length 0 σ 0 y = log (D σ y) := by simp [Single.length]
  rw [Single.field,Frame.source,Single.window,add_zero,cut_one
    (zero_lt_one.trans_le (h₀.trans hw)) (hy.trans hw),one_mul,hu,exp_log hp,gain]
  exact mul_le_mul ((inv_le_inv₀ (by norm_num) (pow_pos hp 3)).mpr (pow_le_pow_left₀ hp.le hd.2 3))
    (hB.2 _ _ (log_nonneg hd.1)).1 (inv_nonneg.mpr (zero_le_one.trans hB.1))
    (inv_nonneg.mpr (pow_nonneg hp.le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Shell
end
