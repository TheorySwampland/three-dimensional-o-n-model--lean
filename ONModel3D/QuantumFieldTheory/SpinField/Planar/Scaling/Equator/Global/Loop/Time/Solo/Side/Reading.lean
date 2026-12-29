module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Doubling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Lower.Charge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On a single dyadic window keep the three measured arm values.
Both side contacts retain a power of the lower edge. Only the fixed
terminal scale is charged without this additional factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Side

open Filter MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion
open Inner.Far Inner.Polygon Window.Pulse
open Probe.Straight.Side.Sector (farLog armLength)

variable {S : Finset Sweep.Site → ℝ} {M b β C d : ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}

def delay (b : ℝ) := log (b^(3/4:ℝ) / 10000)

def reading (V : ℝ → ℝ) (b x : ℝ) :=
  1 + 2*b^(1/8:ℝ)*V (x+log (1/1000)) + 2*b^(1/8:ℝ)*V (x+delay b) + 8*V (x+log 2)

theorem arm_measurable (hs : StripEntropy S M) : Measurable (Tube.arm S 1) := by
  rw [show Tube.arm S 1 = Probe.Straight.arm S 1 by
    funext t
    rw [Probe.Straight.arm,div_one]]
  exact Probe.Straight.Edge.measurable_arm hs one_pos

theorem arm_nonneg (hs : StripEntropy S M) (t : ℝ) : 0 ≤ Tube.arm S 1 t := by
  simpa only [Probe.Straight.arm,div_one] using (Probe.Straight.Edge.arm_bounds hs one_pos t).1

private theorem contact (hs : StripEntropy S M) (x : ℝ) {v : ℝ} (hv : 1 ≤ v) :
    excess S (exp x) (v*exp x) ≤ v * Tube.arm S 1 x := by
  have h := Probe.Straight.arm_anti hs one_pos hv x
  rw [Probe.Straight.arm,Probe.Straight.arm,div_one,div_le_iff₀' (zero_lt_one.trans_le hv)] at h
  rwa [mul_comm v (exp x)]

private theorem first (hs : StripEntropy S M) (hb : 0 < b) (x : ℝ) :
    b^(-(1/8):ℝ) + excess S (exp x/1000) (2*(exp x/1000)) +
      excess S (exp x * b^(3/4:ℝ)/10000) (2*(exp x * b^(3/4:ℝ)/10000)) ≤
    3 * (b^(-(1/8):ℝ) * reading (Tube.arm S 1) b x) := by
  have h₁ := contact hs (x+log (1/1000)) one_le_two
  have h₂ := contact hs (x+delay b) one_le_two
  rw [exp_add,exp_log (by norm_num),← mul_div_assoc,mul_one] at h₁
  rw [show exp (x+delay b) = exp x * b^(3/4:ℝ)/10000 by
    rw [delay,exp_add,exp_log (by positivity),← mul_div_assoc]] at h₂
  refine (add_le_add (add_le_add le_rfl h₁) h₂).trans ?_
  have ha := arm_nonneg hs (x+log (1/1000))
  have hc := arm_nonneg hs (x+delay b)
  have ht := arm_nonneg hs (x+log 2)
  have hp : 0 < b^(1/8:ℝ) := by positivity
  rw [reading,rpow_neg hb.le]
  field_simp
  linarith only [mul_nonneg hp.le ha,mul_nonneg hp.le hc,ht]

private theorem terminal (hs : StripEntropy S M) (hb : b ∈ Ioc 0 1) (x : ℝ) :
    excess S (2*exp x) ((8*reach b)*(2*exp x)) ≤
      reach b * reading (Tube.arm S 1) b x := by
  have hr : 1 ≤ reach b :=
    one_le_rpow_of_pos_of_le_one_of_nonpos hb.1 hb.2 (by norm_num)
  have ht := contact hs (x+log 2) (show 1 ≤ 8*reach b by linarith only [hr])
  rw [exp_add,exp_log two_pos,mul_comm (exp x)] at ht
  refine ht.trans ?_
  rw [mul_comm 8,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hr)
  rw [reading]
  have ha := arm_nonneg hs (x+log (1/1000))
  have hc := arm_nonneg hs (x+delay b)
  have hp := hb.1
  exact le_add_of_nonneg_left (by positivity)

theorem column (h : Tube.Box S U R) (hs : StripEntropy S M)
    (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hc : 0 ≤ C) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound U R ω C d) :
    ∃ K ≥ (0:ℝ), ∀ β ∈ Ioc (0:ℝ) (1/1000000), ∀ b ∈ Ioc 0 (β/4), ∀ x,
      (∫ z in Icc x (x+log 2), shellLog S (armLength 8) β b z) ≤
        K*reading (Tube.arm S 1) b x*b^(1/8:ℝ) +
          (2*b*(8/β))*(∫ z in Icc x (x+log 2), farLog S (1/128) β z) := by
  obtain ⟨E,hE,hside⟩ := Probe.Straight.Side.Column.exists_side_bound h hs hc hw
  obtain ⟨D,hD,hbottom⟩ := Probe.Straight.Side.Column.exists_bottom_bound h hs hc hw
  refine ⟨120000*E+4*D+2,by positivity,fun β hβ b hb x => ?_⟩
  let g := Inner.Far.Column.actual (exp x) β b
  have hv : g.Valid := Inner.Far.Column.actual_valid (exp_pos x) hβ hb
  obtain ⟨G,hi,hg,hc'⟩ := hbottom g hv
  obtain ⟨hj,hh⟩ := hv.layer_charge hs he hf (hside g hv (Inner.Far.Column.actual_floor _ _ _))
    hi hg hc'
  have hp := hb.1
  have hA : 1 ≤ reading (Tube.arm S 1) b x := by
    have ha := arm_nonneg hs (x+log (1/1000))
    have hd := arm_nonneg hs (x+delay b)
    have ht := arm_nonneg hs (x+log 2)
    rw [reading]
    linarith only [mul_nonneg (by positivity : 0 ≤ 2*b^(1/8:ℝ)) ha,
      mul_nonneg (by positivity : 0 ≤ 2*b^(1/8:ℝ)) hd,ht]
  refine (Probe.Straight.Side.Sector.shell_window hs hf he hβ hb x _ hj hh).trans
    (add_le_add (Probe.Straight.Side.collect hv hE.le hD.le hA ?_ ?_) le_rfl)
  · rw [hv.depth_eq]
    exact first hs hp x
  exact terminal hs ⟨hp,hv.b_small⟩ x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Side
end
