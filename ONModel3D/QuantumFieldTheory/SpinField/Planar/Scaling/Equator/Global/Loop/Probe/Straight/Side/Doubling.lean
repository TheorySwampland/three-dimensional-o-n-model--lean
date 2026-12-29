module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Collect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Column.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Sector.ShellWindow
public import UniqueCFT.Entropy.Inner.Far.Charge
public import UniqueCFT.Entropy.Inner.Far.BridgeBase
import Mathlib.Tactic.Positivity

/-! The finite-volume side and bottom fees control each doubling interval using one global eight-arm estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion


variable {S : Finset Sweep.Site → ℝ} {M β : ℝ}

open Inner.Far Inner.Polygon
open Side.Sector (farLog armLength)
open Window.Pulse

variable {C d A b : ℝ} {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}

def Doubling (S : Finset Sweep.Site → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ β ∈ Ioc (0:ℝ) (1/1000000), ∀ b ∈ Ioc 0 (β/4), ∀ x,
    (∫ s in Icc x (x+log 2), shellLog S (armLength 8) β b s) ≤
      K*b^(1/8:ℝ) + (2*b*(8/β))*(∫ s in Icc x (x+log 2), farLog S (1/128) β s)

private theorem arm_unit (hs : StripEntropy S M) (ha : ∀ r > 0, excess S r (8*r) ≤ A)
    {r : ℝ} (hr : 0 < r) : excess S r (2*r) ≤ A := by
  have hu := Tube.arm_mono hs (log r) (show (2:ℝ) ∈ Ici 0 from zero_le_two)
    (show (8:ℝ) ∈ Ici 0 by norm_num) (by norm_num)
  change Tube.arm S 2 (log r) ≤ Tube.arm S 8 (log r) at hu
  rw [Tube.arm,Tube.arm,exp_log hr,mul_comm r 2,mul_comm r 8] at hu
  exact hu.trans (ha r hr)

private theorem arm_terminal (hs : StripEntropy S M) (ha : ∀ r > 0, excess S r (8*r) ≤ A)
    {r : ℝ} (hr : 0 < r) (hb : b ∈ Ioc 0 1) :
    excess S r ((8 * reach b)*r) ≤ reach b * A := by
  have hn : 1 ≤ reach b := one_le_rpow_of_pos_of_le_one_of_nonpos hb.1 hb.2 (by norm_num)
  have hx := arm_anti hs (by norm_num : (0:ℝ)<8)
    (le_mul_of_one_le_right (by norm_num) hn) (log r)
  rw [arm,arm,Tube.arm,Tube.arm,exp_log hr,mul_comm r (8*_),mul_comm r 8,
    div_le_div_iff₀ (by positivity) (by norm_num)] at hx
  linarith only [hx,mul_le_mul_of_nonneg_left (ha r hr) (zero_le_one.trans hn)]

theorem doubling (h : Tube.Box S U R) (hs : StripEntropy S M)
    (he : ExteriorDecay S) (hf : Inner.FlipInvariant S)
    (hc : 0 ≤ C) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound U R ω C d)
    (hA : 1 ≤ A) (ha : ∀ r > 0, excess S r (8*r) ≤ A) : Doubling S := by
  obtain ⟨E,hE,hside⟩ := Side.Column.exists_side_bound h hs hc hw
  obtain ⟨D,hD,hbottom⟩ := Side.Column.exists_bottom_bound h hs hc hw
  refine ⟨(120000*E+4*D+2)*A,by positivity,fun β hβ b hb x => ?_⟩
  let g := Inner.Far.Column.actual (exp x) β b
  have hv : g.Valid := Inner.Far.Column.actual_valid (exp_pos x) hβ hb
  have hp : b ∈ Ioc 0 1 := ⟨hb.1,hv.b_small⟩
  obtain ⟨G,hi,hg,hc'⟩ := hbottom g hv
  obtain ⟨hj,hh⟩ := hv.layer_charge hs he hf (hside g hv (Inner.Far.Column.actual_floor _ _ _))
    hi hg hc'
  refine (Side.Sector.shell_window hs hf he hβ hb x _ hj hh).trans
    (add_le_add (collect hv hE.le hD.le hA ?_ ?_) le_rfl)
  · have hu : A ≤ g.b^(-(1/8):ℝ)*A := le_mul_of_one_le_left (zero_le_one.trans hA)
      (one_le_rpow_of_pos_of_le_one_of_nonpos hv.edge.1 hv.b_small (by norm_num))
    have hg := one_le_rpow_of_pos_of_le_one_of_nonpos hv.edge.1 hv.b_small
      (by norm_num : -(1/8:ℝ) ≤ 0)
    linarith only [arm_unit hs ha (div_pos hv.scale (by norm_num : (0:ℝ)<1000)),
      arm_unit hs ha hv.depth_pos, hu,le_mul_of_one_le_right (zero_le_one.trans hg)
        (show 1 ≤ A from hA)]
  exact arm_terminal hs ha (mul_pos two_pos (exp_pos _)) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end
