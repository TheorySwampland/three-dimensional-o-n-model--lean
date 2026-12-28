module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label.Square
import Mathlib.Tactic.Abel

/-! Same-sign exchange for the split insertion, with two different
positive endpoints. One of them is the anchor for all three edges.
The identities also apply to coincident labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.Bridge NonGaussian.Dipole
open Return (Active)
open Collision (State)
open XY (evaluation)

variable {ν : State}

local macro "collect_split" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_mul, ofMul_div, ofMul_one]
             abel))

/-- Exchange the intermediate point with either negative label.
The common positive label is cancelled before applying the switch. -/
theorem triangle (hν : Active ν) (x y u v w : Site) :
    fourPoint ν x y u v * twoPoint ν (x-w) ≤
      fourPoint ν x y w v * twoPoint ν (x-u) +
      fourPoint ν x y u w * twoPoint ν (x-v) := by
  let p := evaluation x * evaluation y / (evaluation u * evaluation v)
  let q := evaluation x / evaluation w
  have hs := hν.corr_leg p q w [y] [u,v] (by
    simp only [p, q, Arm.labels_cons, Arm.labels_nil]
    collect_split)
  have hu : p * evaluation u / evaluation w =
      evaluation x * evaluation y / (evaluation w * evaluation v) := by unfold p; collect_split
  have hv : p * evaluation v / evaluation w =
      evaluation x * evaluation y / (evaluation u * evaluation w) := by unfold p; collect_split
  have hq (t : Site) : q * evaluation w / evaluation t = evaluation x / evaluation t := by
    unfold q
    collect_split
  simp only [Arm.legSum_cons, Arm.legSum_nil, add_zero, hu, hv, hq,
    Return.Label.corr_four, hν.corr_dipole] at hs
  rw [show corr ν p = _ from Return.Label.corr_four ν x y u v,
    show corr ν q = _ from hν.corr_dipole x w] at hs
  exact hs

/-- Center the background at the negative leg before using the
whole-lattice two-visit inequality. -/
theorem center (hν : Active ν) (x y u v : Site) :
    fourPoint ν x y u v = fourPoint ν 0 (y-x) (u-x) (v-x) := by
  let f (σ : SpinConfiguration 2) :=
    XY.re (XY.point (σ 0) * XY.point (σ (y-x)) / (XY.point (σ (u-x)) * XY.point (σ (v-x))))
  have hf : Continuous f := by unfold f; apply XY.continuous_re.comp; fun_prop
  have h := integral_translate x ν hf
  rw [(translationInvariant_iff _).mp hν.regular.reflection.stationary x] at h
  simpa only [fourPoint, f, shift, add_zero, add_sub_cancel] using h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split
