module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Spot.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Spot.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Deposit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Factor out the exact moving magnetic unit before comparing spatial cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut_mem cut_one)
open Source.Motion (D D_pos)
open Source.Lattice (chartDecay chartDecay_pos Window)
open QFTInfra.Foundation (Point radius)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {w : Window}
    {s t E B C R d h : ℝ} {x y c : Point 2}

variable {i k : Site}


def mask (R : ℝ) (x : Point 2) := smoothTransition (2-radius x^2/R^2)

theorem mask_mem (R : ℝ) (x : Point 2) : mask R x ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem mask_one (hr : 0 < R) (hx : 2*‖x‖ ≤ R) : mask R x = 1 := by
  have hu := (Collision.Ring.radius_le_two_norm x).trans hx
  have hs := pow_le_pow_left₀ (show 0 ≤ radius x from sqrt_nonneg _) hu 2
  exact smoothTransition.one_of_one_le (by
    linarith only [(div_le_one (pow_pos hr _)).mpr hs])

theorem move_norm (t : ℝ) (c y : Point 2) : ‖y+c‖ = exp t * ‖move t c y‖ := by
  rw [move,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),← mul_assoc,← exp_add,
    add_neg_cancel,exp_zero,one_mul]

theorem Setup.cut (p : Setup F w t R d) (hy : ‖move t c y-x‖ ≤ d*(1+‖x‖))
    (hu : 12*d*(1+‖x‖) < 1) :
    Single.window w c y = mask R x := by
  have hm : 2*‖x‖ ≤ R := by
    apply le_of_mul_le_mul_left _ p.small.1
    linarith only [p.small.1,p.radius,hu,mul_nonneg p.small.1.le (norm_nonneg x)]
  have hk := (Spot.near p.small.2 hy).2
  have hq : ‖y+c‖ ≤ w.f := by
    have he := (exp_le_exp.mpr p.time.2).trans exp_one_lt_three.le
    rw [move_norm t]
    refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
    apply le_of_mul_le_mul_left _ p.small.1
    linarith only [hu,p.width,p.small.1,mul_le_mul_of_nonneg_left hk p.small.1.le,
      mul_nonneg p.small.1.le (norm_nonneg x)]
  rw [Single.window,cut_one p.window hq,mask_one p.radius_pos hm]

theorem gain_move (ν : ProbabilityMeasure (SpinConfiguration 2)) (j t : ℝ) (hs : 0 < s)
    (c y : Point 2) :
    gain ν j (exp (Single.length t s c y)) =
    gain ν j (exp t) * gain ν (j+t) (chord s (move t c y)) := by
  have he : Single.length t s c y = t + log (chord s (move t c y)) := by
    rw [Single.length,chord_D,move]
  have hv := chord_pos hs.le (move t c y)
  rw [he,gain,log_exp,exp_add,exp_log hv,gain,log_exp,gain,← add_assoc]
  have hp := amp_pos ν (j+t)
  field_simp

theorem field_factor (F : Frame) (w : Window) (t : ℝ) (hs : 0 < s) (c y : Point 2) :
    Single.field F w t s c y =
      Single.window w c y * (gain F.ν F.t (exp t) * gain F.ν (F.t+t) (chord s (move t c y))) := by
  rw [Single.field,Frame.source,gain_move _ _ _ hs]

theorem unit_factor (F : Frame) (t : ℝ) :
    F.cellUnit * gain F.ν F.t (exp t) = Grid.scale F.ν (F.t+t) * ratio (F.t+t)^3 := by
  have hp := amp_pos F.ν F.t
  have hn : (0:ℝ) < Equator.Quiet.Profile.width (F.t+t) := Nat.cast_pos.mpr (width_pos _)
  rw [Frame.cellUnit,gain,log_exp,Grid.scale,ratio,exp_add]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot
end
