module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label.Square.Local
import Mathlib.Tactic.Abel

/-! The labelled six-point exchange and the near-leg square bound
at the temperature of the row. No shift to a critical state is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label

open MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.Bridge NonGaussian.Dipole
open NonGaussian.Dipole.Label (Far)
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open Collision (State)
open XY (evaluation)

variable {ν : State} {r : ℕ} {x y u v : Site}

local macro "collect_legs" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_mul, ofMul_div, ofMul_pow, ofMul_one, ofMul_inv]
             abel))

theorem corr_kernel (hν : Active ν) (x y : Site) :
    corr ν (evaluation x ^ 2 / evaluation y ^ 2) = Charge.kernel ν (x-y) := by
  rw [← hν.integral_kernel x y]
  simp only [div_pow]
  rfl

theorem corr_four (ν : State) (p q x y : Site) :
    corr ν (evaluation p * evaluation q / (evaluation x * evaluation y)) =
      fourPoint ν p q x y := rfl

/-- Transfer one of the two labels at `x`. The two possible recipients
are `y` and `v`, including when their underlying sites coincide. -/
theorem six_upper (hν : Active ν) (x y u v : Site) :
    mixed ν x y u v * twoPoint ν (x-y) ≤ Charge.kernel ν (x-y) * fourPoint ν x u y v +
      fourPoint ν x x y v * fourPoint ν y y x u := by
  let p := evaluation x ^ 2 / evaluation y ^ 2 * (evaluation u / evaluation v)
  let q := evaluation x / evaluation y
  have hs := hν.corr_leg p q x [u] [y,v] (by
    simp only [p, q, Arm.labels_cons, Arm.labels_nil]
    collect_legs)
  have h₁ : p * evaluation y / evaluation x =
      evaluation x * evaluation u / (evaluation y * evaluation v) := by unfold p; collect_legs
  have h₂ : q * evaluation x / evaluation y = evaluation x ^ 2 / evaluation y ^ 2 := by
    unfold q
    collect_legs
  have h₃ : p * evaluation v / evaluation x =
      (evaluation y * evaluation y / (evaluation x * evaluation u))⁻¹ := by unfold p; collect_legs
  have h₄ : q * evaluation x / evaluation v =
      evaluation x * evaluation x / (evaluation y * evaluation v) := by unfold q; collect_legs
  have hm : corr ν p = mixed ν x y u v := rfl
  simp only [Arm.legSum_cons, Arm.legSum_nil, add_zero, h₁, h₂, h₃, h₄,
    corr_inv, corr_kernel hν, corr_four, hm, show corr ν q = _ from hν.corr_dipole x y] at hs
  exact hs.trans_eq (by rw [mul_comm (fourPoint ν x u y v), mul_comm (fourPoint ν y y x u)])

theorem square (hν : Active ν)
    (hxy : Far r x y) (huv : Far r u v) (hxv : Far r x v) (hyu : Far r y u)
    (he : twoPoint ν (x-y) = axial ν r) :
    mixed ν x y u v ≤ 66 * amplitude ν (r/4)^2 * axial ν r := by
  let A := axial ν r
  let B := amplitude ν (r/4)
  have ha : 0 < A := hν.axial_pos r
  have hb : 0 < B := hν.amplitude_pos _
  apply le_of_mul_le_mul_right _ ha
  have ht := six_upper hν x y u v
  rw [he] at ht
  refine ht.trans ?_
  have hk : Charge.kernel ν (x-y) ≤ B^2 := by
    unfold B amplitude
    rw [Real.sq_sqrt (show 0 ≤ Charge.axial ν (r/4) from (hν.kernel_pos _).le)]
    exact charge hν (hxy.mono (Nat.div_le_self _ _))
  have hw : fourPoint ν x u y v ≤ 2*A^2 := by
    refine (point_upper hν x u y v).trans ?_
    exact (add_le_add
      (mul_le_mul (magnetic hν hxy.symm) (magnetic hν huv.symm) (hν.twoPoint_nonneg _) ha.le)
      (mul_le_mul (magnetic hν hxv.symm) (magnetic hν hyu) (hν.twoPoint_nonneg _) ha.le)).trans_eq
        (by unfold A; ring)
  have hx : fourPoint ν x x y v ≤ 8 * B * A := local_upper hν hxy.symm hxv.symm
  have hy : fourPoint ν y y x u ≤ 8 * B * A := local_upper hν hxy hyu.symm
  have hn : 0 ≤ fourPoint ν x u y v := by
    rw [← corr_four]
    exact hν.corr_nonneg _
  exact (add_le_add (mul_le_mul hk hw hn (sq_nonneg B))
    (mul_le_mul hx hy (hν.H_nonneg y x u) (by positivity))).trans_eq (by
      change _ = 66 * B^2 * A * A
      ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label
