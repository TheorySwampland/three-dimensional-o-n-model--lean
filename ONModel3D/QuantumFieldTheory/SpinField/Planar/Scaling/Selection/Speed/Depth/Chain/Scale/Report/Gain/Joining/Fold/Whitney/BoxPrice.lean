module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Reindex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Crop.Size
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay for every fixed power of the logarithmic observation box in the scale used by the common physical panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1000000

open Filter Asymptotics Meet Meet.Green
open Actual.Residual (unitScale unit_positive unit_exact window_units absorb_nat)
open Selection.Path.Move (window_bound)
open Meet.Taylor (slow_const slow_add slow_pow slow_of_poly)
open scoped Topology

variable {l : Filter ℕ} {w a y : ℕ → ℝ} {S : ℕ → ℕ}

theorem log_bound (hw : PositiveScale l w) (B : ℕ) :
    (fun s => (depth w B s:ℝ)) =O[l] window w := by
  refine IsBigO.of_bound (B+1:ℝ) ?_
  filter_upwards [hw.large,hw.upper_depth B] with s hs hu
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (zero_le_one.trans hs)]
  exact hu

theorem log_price (hw : PositiveScale l w) (hy : PositiveScale l y)
    (ht : window w =O[l] window y) (B r : ℕ) :
    Slow l y (fun s => ((depth w B s ^ r:ℕ):ℝ)) := by
  have hx := ((log_bound hw B).trans ht).pow r
  simpa only [Nat.cast_pow] using slow_of_poly hy hx

theorem relative (hw : PositiveScale l w) (ha : PositiveScale l a) (h : a =O[l] w) :
    window w =O[l] window (unitScale a) := by
  refine (window_bound hw ha h).trans (IsBigO.of_bound 64 ?_)
  filter_upwards [ha.large,(unit_positive ha).large,window_units ha] with s ha hs hu
  rw [Real.norm_of_nonneg (zero_le_one.trans ha),Real.norm_of_nonneg (zero_le_one.trans hs)]
  exact hu.2

theorem slow_cancel (hy : PositiveScale l y) {f : ℕ → ℝ} (hf : Slow l y f) :
    ∀ᶠ s in l, y s * f s ≤ 1 := by
  have hu := ((scale_rate hy).mul (hf (1/2) (by norm_num))).congr_right (rate_mul y 1 (-(1/2)))
  exact (hu.trans_tendsto (rate_small hy (by norm_num))).eventually_le_const one_pos

theorem fits (hw : PositiveScale l w) (hy : PositiveScale l y)
    (ht : window w =O[l] window y) (hs : Actual.Overlap.Wide l y S) (B r : ℕ) :
    ∀ᶠ s in l, depth w B s ^ r ≤ S s := by
  filter_upwards [hy.pos,hs.payment hy 1 1,slow_cancel hy (log_price hw hy ht B r)]
    with s hp he hu
  rw [pow_one] at he
  exact Nat.cast_le.mp (le_of_mul_le_mul_left (hu.trans he) hp)

theorem raise (hw : PositiveScale l w) (ha : PositiveScale l a) (h : a =O[l] w) (M : ℕ) :
    ∀ᶠ s in l, a s^(M+1) ≤ w s^M := by
  obtain ⟨C,_,hc⟩ := (h.pow (M+1)).exists_pos
  filter_upwards [hw.pos,ha.pos,hc.bound,absorb_nat hw (Nat.lt_succ_self M) C]
    with s hp he ht hu
  rw [Real.norm_of_nonneg (pow_nonneg he.le _),Real.norm_of_nonneg (pow_nonneg hp.le _)] at ht
  exact ht.trans hu

def effort (M : ℕ) := 64*(M+1)+1

theorem effort_large (M : ℕ) : 4 ≤ effort M := by unfold effort; omega

theorem box_price (hw : PositiveScale l w) (ha : PositiveScale l a) (h : a =O[l] w)
    (M B r d : ℕ) :
    ∀ᶠ s in l, ∀ R ≤ depth w B s ^ r,
      2 * unitScale a s ^ effort M * (1+(R:ℝ))^d ≤ w s^M := by
  have hy := unit_positive ha
  have hf := (slow_const hy 2).mul (slow_pow hy
    (slow_add (slow_const hy 1) (log_price hw hy (relative hw ha h) B r)) d)
  filter_upwards [ha.pos,hy.pos,slow_cancel hy hf,raise hw ha h M] with s hp he ht hu R hR
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add_right (Nat.cast_le.mpr hR) _) d) (by positivity)).trans ?_
  rw [effort,pow_succ,unit_exact hp]
  refine le_trans ?_ ((mul_le_of_le_one_right (pow_nonneg hp.le (M+1)) ht).trans hu)
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
