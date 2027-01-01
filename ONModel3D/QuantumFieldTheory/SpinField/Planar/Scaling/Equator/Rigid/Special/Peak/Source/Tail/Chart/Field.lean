module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A global envelope for the actual compact field. Removing its
cutoff costs no power of the cutoff radius in the pointwise price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_zero)
open Critical Motion
open scoped Topology

open Diagonal (active_radius duration time_inside)

variable {u : Ultrafilter ℕ} {P : LengthPair} {F : ℕ → Frame} {w : ℕ → Window}
    {a τ σ : ℕ → ℝ} {t s ε n h d C H R T : ℝ} {x y : Point 2}

variable {v K : ℝ}

open NonGaussian Stress.Fixed
open Equator.Quiet.Profile (gain amp amp_pos amp_ratio gain_pos)
open Equator.Quiet.Profile.Insertion (PositiveSource CompactSource cut_one cut_smooth cut_compact)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {G : Frame} {B L : ℝ}

def chartDecay (y : Point 2) := (1+‖y‖)^(-(17/4:ℝ))

theorem chartDecay_pos (y : Point 2) : 0 < chartDecay y := by
  unfold chartDecay
  positivity

theorem chartDecay_le (y : Point 2) : chartDecay y ≤ Decay.density y := by
  have he : 1+quadratic y ≤ (1+‖y‖)^2 := by linarith only [quadratic_norm y,norm_nonneg y]
  have hg := add_pos_of_pos_of_nonneg one_pos (quadratic_nonneg y)
  refine le_trans ?_ (rpow_le_rpow_of_nonpos hg he (by norm_num : (-2:ℝ) ≤ 0))
  rw [← rpow_natCast,← rpow_mul (by positivity)]
  exact rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg y)) (by norm_num)

theorem sourcePrice_pos (hB : 1 ≤ B) (hK : 1 ≤ K) : 0 < sourcePrice B K := by
  have hb := zero_lt_one.trans_le hB
  have hc := zero_lt_one.trans_le (lengthCost_one hK)
  unfold sourcePrice
  positivity

theorem Units.field (h : Units t s x v K) (hb : scalePrice G.ν B) (L : ℝ) (y : Point 2) :
    G.source (cut L) (lengthLog t s x v) y ∈ Icc (0:ℝ)
      (cut L y * (sourcePrice B K * chartDecay y)) := by
  have hw := (cut_mem L y).1
  exact ⟨mul_nonneg hw (gain_pos (exp_pos _)).le,
    mul_le_mul_of_nonneg_left (h.gain_price hb G.t y) hw⟩

theorem Units.field_le (h : Units t s x v K) (hb : scalePrice G.ν B) (L : ℝ) (y : Point 2) :
    G.source (cut L) (lengthLog t s x v) y ≤ sourcePrice B K * chartDecay y :=
  (h.field hb L y).2.trans (mul_le_of_le_one_left
    (mul_pos (sourcePrice_pos hb.1 h.one) (chartDecay_pos y)).le (cut_mem _ _).2)

theorem Units.positive_source (h : Units t s x v K) (hν : IsFreeBoundaryState betaChi G.ν)
    (hb : scalePrice G.ν B) (hL : 0 < L) :
    PositiveSource (G.source (cut L) (lengthLog t s x v)) (sourcePrice B K) := by
  have hc : Continuous (fun r => gain G.ν G.t (exp r)) :=
    continuous_iff_continuousAt.mpr fun t => (Source.Insertion.gain_hasDerivAt_exp hν G.t t).continuousAt
  have hm : Continuous (G.source (cut L) (lengthLog t s x v)) :=
    (cut_smooth L).continuous.mul (hc.comp (length_smooth t h.positive.le x v).continuous)
  have ha : HasCompactSupport (G.source (cut L) (lengthLog t s x v)) :=
    (cut_compact hL).mul_right
  exact ⟨⟨hm.integrable_of_hasCompactSupport ha,ha⟩,fun y =>
    ⟨(h.field hb L y).1,(h.field_le hb L y).trans (mul_le_of_le_one_right
      (sourcePrice_pos hb.1 h.one).le ((chartDecay_le y).trans (Decay.unit y)))⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
