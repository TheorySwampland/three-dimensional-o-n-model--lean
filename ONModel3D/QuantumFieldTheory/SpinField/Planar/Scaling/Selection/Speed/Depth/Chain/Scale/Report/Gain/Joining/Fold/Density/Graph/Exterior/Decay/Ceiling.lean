module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay.Shell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Enclose all lattice addresses, including a full terminal shell, in one exponential volume bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay

open Critical Filter Finset MeasureTheory Real PowerSeries Network
open WordJet (Direction testNorm)
open Network.Flow (Frame Tuning)
open QFTInfra.Foundation (Point radius)
open Lag.Puncture.Tile (address)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Lag.Endcap
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {i : Fin F.ends.count}
    {m j n k : ℕ} {g a : Spacing} {c : Site} {z : Point 2}

def ceiling (F : Frame κ) (N : Tuning κ) : ℝ :=
  log (2*(F.period^2*F.period^N.hollow)*F.ratio.val^3)

theorem ceiling_nonneg (F : Frame κ) (N : Tuning κ) : 0 ≤ ceiling F N :=
  log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    one_le_two (one_le_mul_of_one_le_of_one_le (one_le_pow₀ F.period_gt.le)
      (one_le_pow₀ F.period_gt.le))) (one_le_pow₀ F.ratio_ge))

theorem Band.limit (h : Band F N (Signal.step F j) g n c)
    (hs : Range F j g) (hj : 1 ≤ j) (hn : n ≤ j) :
    ‖c‖ ≤ exp (ceiling F N*j) := by
  have hh := F.period_pos
  have hr : 0 < F.ratio.val := F.ratio.property
  refine h.upper.trans ?_
  rw [scaled_wall,ceiling,mul_comm _ (j:ℝ),exp_natCast_mul,
    exp_log (mul_pos (mul_pos two_pos (mul_pos (pow_pos hh 2) (pow_pos hh _))) (pow_pos hr 3))]
  rw [mul_pow,mul_pow,mul_pow,← pow_mul (F.ratio.val : ℝ)]
  rw [show 2 * (scale (Signal.step F j) g * F.period^N.hollow * F.ratio.val^(n+1)) *
      F.ratio.val = 2 * (scale (Signal.step F j) g * F.period^N.hollow) *
      F.ratio.val^(n+1+1) by rw [pow_succ _ (n+1)]; ring]
  have hw : F.period^N.hollow ≤ (F.period^N.hollow)^j :=
    le_self_pow₀ (one_le_pow₀ F.period_gt.le) (by omega)
  have hb : scale (Signal.step F j) g * F.period^N.hollow ≤
      (F.period^2)^j*(F.period^N.hollow)^j := by
    rw [← pow_mul]
    exact mul_le_mul hs.high hw (by positivity) (by positivity)
  exact mul_le_mul (mul_le_mul (le_self_pow₀ one_le_two (by omega)) hb
    (mul_nonneg (zero_le_one.trans hs.one) (by positivity)) (by positivity))
    (pow_le_pow_right₀ F.ratio_ge (by omega)) (pow_pos hr _).le (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay
end
