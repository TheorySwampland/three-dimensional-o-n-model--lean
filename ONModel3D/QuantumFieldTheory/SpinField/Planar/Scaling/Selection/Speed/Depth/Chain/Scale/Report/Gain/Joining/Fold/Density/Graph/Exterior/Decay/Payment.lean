module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay.Ceiling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay.Integral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absorb the uniform pointwise error into the shell inverse cube and use the remaining half of the small exponential allowance for the physical volume. -/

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

open Lag.Endcap.Gap (exponent)
variable {ε G δ : ℝ} {v : Direction}

def error (F : Frame κ) (N : Tuning κ) (k : ℕ) := 3*ceiling F N + rate F k

theorem error_nonneg (hf : Flow.Fit F) (N : Tuning κ) (k : ℕ) :
    0 ≤ error F N k :=
  add_nonneg (mul_nonneg (by norm_num) (ceiling_nonneg ..)) (rate_pos hf _).le

theorem residual (he : 0 ≤ ε) (hd : 0 ≤ δ) (hn : n ≤ j)
    (hc : 0 < ‖c‖) (hg : ‖c‖ ≤ exp (G*j)) :
    exp (-(3*G+δ)*j) ≤ exp (ε*j-δ*n)*(‖c‖^3)⁻¹ := by
  have hh : exp (-(3*(G*j))) ≤ (‖c‖^3)⁻¹ := by
    rw [exp_neg,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,exp_natCast_mul]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_left₀ hc.le hg _)
  rw [show -(3*G+δ)*j = -δ*j + -(3*(G*j)) by ring,exp_add]
  refine mul_le_mul (exp_le_exp.mpr ?_) hh (exp_pos _).le (exp_pos _).le
  linarith only [mul_nonneg he (Nat.cast_nonneg (α := ℝ) j),mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr hn) hd]

theorem Band.pay (h : Band F N (Signal.step F j) g n c) (hf : Flow.Fit F)
    (hs : Range F j g) (hj : 1 ≤ j) (hn : n ≤ j) (he : 0 ≤ ε)
    (hv : testNorm k 1 v ≤ exp (ε*j)*(‖c‖^3)⁻¹*
      ((diameter (Signal.step F j) g:ℝ)/‖c‖)^exponent k + exp (-error F N k*j)) :
    testNorm k 1 v ≤ (2*exp (ε*j-rate F k*n))*(‖c‖^3)⁻¹ := by
  have hh := residual he (rate_pos hf k).le hn h.positive (h.limit hs hj hn)
  rw [mul_assoc, two_mul]
  refine hv.trans (add_le_add ?_ hh)
  rw [show ε*j-rate F k*n = ε*j+ -rate F k*n by ring,exp_add]
  exact (mul_le_mul_of_nonneg_left (h.price hf hs.one k) (by positivity)).trans_eq
    (mul_right_comm ..)

local notation "v₀" => Letter.Period.Magnetic.Recovery.Local.Grid.unit

theorem reserve (F : Frame κ) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      v₀ * F.ratio.val^3 * 64 * 2 ≤ exp (ε/2*j) :=
  (tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
    (half_pos he))).eventually_ge_atTop _

theorem pay (h : v₀ * F.ratio.val^3 * 64 * 2 ≤ exp (ε/2*j)) (t : ℝ) :
    v₀ * F.ratio.val^3 * 64 * (2*exp (ε/2*j-t)) ≤ exp (ε*j-t) := by
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq
    (by rw [← exp_add]; congr 1; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay
end
