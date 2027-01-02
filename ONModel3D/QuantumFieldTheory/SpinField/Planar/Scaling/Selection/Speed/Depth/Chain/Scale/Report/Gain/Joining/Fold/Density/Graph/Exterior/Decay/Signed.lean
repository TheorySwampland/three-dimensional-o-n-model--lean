module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Fee.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Retain both signs of the period shift in the doubled domain, uniformly over the chosen logarithmic window. -/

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

open Meet (window depth PositiveScale)
variable {B D : ℕ} {w : ℕ → ℝ} {l : Filter ℕ}

theorem scaled_tone (F : Frame κ) (j : ℕ) (t : ℤ) :
    scale (Signal.step F j) (F.tone t) = F.period^(t+(j:ℤ)) := by
  change F.period^t / (F.period^j)⁻¹ = _
  rw [div_inv_eq_mul,zpow_add₀ F.period_pos.ne',zpow_natCast]

structure Range (F : Frame κ) (j : ℕ) (g : Spacing) : Prop where
  low : F.period^(j/2) ≤ scale (Signal.step F j) g
  high : scale (Signal.step F j) g ≤ F.period^(2*j)

theorem range_of_time (F : Frame κ) {t : ℤ} (h : 2*|(t:ℝ)| ≤ j) :
    Range F j (F.tone t) := by
  have ha : -(j:ℤ) ≤ 2*t := by
    have hw : -(j:ℝ) ≤ 2*t := by linarith only [h,neg_le_abs (t:ℝ)]
    exact_mod_cast hw
  have hb : 2*t ≤ (j:ℤ) := by
    have hw : 2*(t:ℝ) ≤ j := by linarith only [h,le_abs_self (t:ℝ)]
    exact_mod_cast hw
  constructor
  · rw [scaled_tone,← zpow_natCast]
    exact zpow_le_zpow_right₀ F.period_gt.le (by omega)
  rw [scaled_tone,← zpow_natCast]
  exact zpow_le_zpow_right₀ F.period_gt.le (by omega)

theorem Range.one (h : Range F j g) : 1 ≤ scale (Signal.step F j) g :=
  (one_le_pow₀ F.period_gt.le).trans h.low

theorem span (hw : PositiveScale l w) (hD : 2*B ≤ D) :
    ∀ᶠ s in l, 2*((B:ℝ)*window w s) ≤ depth w D s := by
  filter_upwards [hw.large] with s hs
  have h : 2*(B:ℝ) ≤ D := by exact_mod_cast hD
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h (zero_le_one.trans hs)).trans (Meet.lower_depth ..)

theorem depth_le {u : ℝ} (hu : 2*u ≤ j) (hn : (n:ℝ) ≤ u) : n ≤ j :=
  Nat.cast_le (α := ℝ) |>.mp (by linarith only [hn,hu,Nat.cast_nonneg (α := ℝ) n])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay
end
