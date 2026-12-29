module

public import UniqueCFT.Selection.PotentialCapWeight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Angle
import Mathlib.Tactic.Linarith

/-! The angular weights of all geometric openings fit under one straight test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion


variable {S : Finset Sweep.Site → ℝ} {M β : ℝ}

variable {θ z : ℝ}

theorem opening_step (z : ℝ) (j : ℕ) :
    256 * Potential.opening z (j+1) ≤ Potential.opening z j := by
  have h : 256 ≤ exp 16 := by
    have he : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he 8
    rw [← exp_natCast_mul] at hh
    exact (show (256:ℝ) = 2^8 by norm_num).le.trans
      (hh.trans (exp_le_exp.mpr (by norm_num)))
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
  unfold Potential.opening
  rw [← exp_add]
  congr 1
  unfold Window.aperture
  push_cast
  ring

private def available (z θ : ℝ) (j : ℕ) :=
  min 256 (4 * Potential.opening z j / θ)

theorem total_far (z : ℝ) (hθ : 0 < θ) (m : ℕ) :
    (∑ j ∈ Finset.range m, farCharge (1/128) (2*Potential.opening z j) 1 θ) ≤ 256 := by
  have step (j : ℕ) :
      farCharge (1/128) (2*Potential.opening z j) 1 θ + available z θ (j+1) ≤
        available z θ j := by
    have hj := show 0 < Potential.opening z j from exp_pos _
    have hu := opening_step z j
    unfold available farCharge
    simp only [farCharge.region (θ := θ) (mul_pos two_pos (show 0 < Potential.opening z j from exp_pos _)) (show 0 < (1/128 : ℝ) by norm_num) (le_refl (1:ℝ)), mul_one]
    split
    · rename_i h
      refine le_min ?_ ?_
      · refine le_trans (add_le_add le_rfl (min_le_right _ _)) ?_
        rw [← add_div, div_le_iff₀ hθ]
        linarith only [h,hu,hj]
      refine le_trans (add_le_add le_rfl (min_le_right _ _)) ?_
      rw [← add_div, div_le_div_iff_of_pos_right hθ]
      linarith only [hu,hj]
    rw [zero_add]
    apply min_le_min le_rfl
    exact div_le_div_of_nonneg_right (by linarith only [hu, hj]) hθ.le
  have hh : (∑ j ∈ Finset.range m, farCharge (1/128) (2*Potential.opening z j) 1 θ) +
      available z θ m ≤ available z θ 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,add_assoc]
      exact (add_le_add le_rfl (step m)).trans ih
  have hn : 0 ≤ available z θ m :=
    le_min (by norm_num) (div_nonneg (mul_nonneg (by norm_num) (exp_pos _).le) hθ.le)
  exact (le_add_of_nonneg_right hn).trans (hh.trans (min_le_left _ _))

theorem far_below {m j : ℕ} (hj : j < m)
    (hu : θ ≤ Potential.opening z m / 2) :
    farCharge (1/128) (2*Potential.opening z j) 1 θ = 0 := by
  have hh := (Potential.opening_valid (B := exp z) le_rfl).order
    (show j+1 ≤ m from hj)
  have hp : 0 < Potential.opening z m := exp_pos _
  unfold farCharge
  simp only [farCharge.region (θ := θ) (mul_pos two_pos (show 0 < Potential.opening z j from exp_pos _)) (show 0 < (1/128 : ℝ) by norm_num) (le_refl (1:ℝ)), mul_one]
  rw [ite_eq_right]
  linarith only [hh,hp,opening_step z j,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end
