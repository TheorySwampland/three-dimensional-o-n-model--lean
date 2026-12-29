module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Crown.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Side.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Transfer each logarithmic tile to its shifted unit arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Crown

open Real Probe.Straight.Crown
open Probe.Straight.Leakage (labels seam extent_bounds)

open Filter Set MeasureTheory
open UniqueCFT.Geometry.Crown
open UniqueCFT.Entropy UniqueCFT.Entropy.Partition UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner.Polygon UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
open Window.Pulse


variable {n : ℕ} {w C d M : ℝ} {S : Finset Sweep.Site → ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}

def delay (n : ℕ) := -log (1000 * (n:ℝ))

private theorem depth_fee (hs : StripEntropy S M) (hn : 256 ≤ n) (x : ℝ) :
    excess S (depth n (exp x)) (8*depth n (exp x)) ≤
      8 * Tube.arm S 1 (x + delay n) := by
  have hh := Probe.Straight.arm_anti hs one_pos (by norm_num : (1:ℝ) ≤ 8) (x + delay n)
  rw [Probe.Straight.arm,Probe.Straight.arm,div_one,div_le_iff₀' (by norm_num : (0:ℝ)<8)] at hh
  have hn' : 0 < (n:ℝ) := by linarith only [cast_large hn]
  unfold Tube.arm at hh ⊢
  have he : exp (x + delay n) = depth n (exp x) := by
    rw [delay,exp_add,exp_neg,exp_log (by positivity),depth,div_eq_mul_inv]
  rw [he,mul_comm _ 8] at hh
  rw [he]
  exact hh

theorem tile_bound (h : Tube.Box S U R) (ht : TranslationInvariant S) (hC : 0 ≤ C)
    (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound U R ω C d)
    (hn : 256 ≤ n) (hv : w ∈ Ioc (0:ℝ) 1) (hnw : 1000 ≤ (n:ℝ)*w) (x : ℝ) :
    (∫ u in Icc x (x+log 2), (∫ y in labels, seam S n w u y)) ≤
      (16*(n:ℝ)^4) * (Probe.Straight.Crown.rate (S {0}) C d 0 + 16*Tube.arm S 1 (x + delay n)) := by
  have hp := Solo.Side.arm_nonneg (h.entropy ht) (x+delay n)
  have ha := local_seam h ht hC hw (mul_nonneg (by norm_num) hp)
    (depth_fee (h.entropy ht) hn x) hn hv hnw (exp_pos x)
  simp only [← mean_exp]
  rw [logarithm (Probe.Straight.Crown.mean S n w)]
  exact ha.trans_eq (by unfold Probe.Straight.Crown.rate; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Crown
end
