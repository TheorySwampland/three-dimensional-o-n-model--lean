module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Sector.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Sector.Radial
public import UniqueCFT.Entropy.Inner.Far.Wing
import Mathlib.Tactic.Linarith

/-! A doubling window pays for the signed entry with the terminal straight arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Sector

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Sweep.Inner
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion

open UniqueCFT.Entropy.Sweep.Inner.Far UniqueCFT.Entropy.Sweep.Inner.Polygon

variable {S : Finset Sweep.Site → ℝ} {M β b θ m t : ℝ}

theorem shell_window (hs : StripEntropy S M) (hf : FlipInvariant S) (he : ExteriorDecay S) (hβ : β ∈ Ioc (0:ℝ) (1/1000000)) (hb : b ∈ Ioc 0 (β/4))
    (x G : ℝ)
    (hg : IntegrableOn (fun r => r * columnGap S β b r)
      (Icc (exp x) (2*exp x)))
    (hh : (∫ r in Icc (exp x) (2*exp x), r * columnGap S β b r) ≤ G) :
    (∫ s in Icc x (x+log 2), shellLog S (armLength 8) β b s) ≤
      2*b*(G + excess S (2*exp x) ((8*reach b)*(2*exp x))) +
        (2*b*(8/β))*(∫ s in Icc x (x+log 2), farLog S (1/128) β s) := by
  have hm : 0 ≤ 8*reach b := mul_nonneg (by norm_num) (rpow_nonneg hb.1.le _)
  obtain ⟨ha,he'⟩ := wing hs (exp_pos x)
    (le_mul_of_one_le_left (exp_pos x).le one_le_two) hm (tilt b) (3*β/8) (skew β)
  obtain ⟨hi,hc⟩ := radial_log_window _ x hg
  obtain ⟨hj,hw⟩ := radial_log_window _ x ha
  have hk := (far_interval hs hβ x).const_mul (8/β)
  have hz := Integrable.add (Integrable.add hi hj) hk
  have hu := integral_mono (shell_integrable_time hs hβ hb x (x+log 2))
    (Integrable.const_mul hz (2*b)) (fun s => shell_bound hs hf he hβ hb s)
  simp only [Pi.add_apply] at hu
  have hsum : IntegrableOn (fun s => (exp s)^2 * columnGap S β b (exp s) +
      (exp s)^2 * arcEntry S (8*reach b) (tilt b) (3*β/8) (skew β) (exp s))
      (Icc x (x+log 2)) := hi.add hj
  rw [integral_const_mul,integral_add hsum hk,integral_add hi hj,integral_const_mul,
    hc,hw] at hu
  refine hu.trans ?_
  rw [mul_add (2*b) (_+_),←mul_assoc (2*b) (8/β)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add hh he')
    (mul_nonneg zero_le_two hb.1.le)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Sector
end
