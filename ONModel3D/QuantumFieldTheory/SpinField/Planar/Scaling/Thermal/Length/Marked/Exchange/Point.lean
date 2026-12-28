module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Control
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch.Exchange

/-! Exchange the second far label while keeping the two far endpoints
distinct. The first far point alone pays for the short dipole. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange

open Collision (State)
open Collision.Fusion (A)
open Collision.Fusion.Estimate (H)
open Return (Active)
open NonGaussian Threshold Bridge
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open NonGaussian.Bridge.Arm
open NearLeg (factor factor_pos)

variable {ν : State} {x x' u v y : Site} {r : ℕ} {K D : ℝ}

theorem six_point (hν : Active ν) (x x' u v y : Site) :
    fourPoint ν x x' y y * fourPoint ν x v y u ≤
      twoPoint ν (x-y) * mixed ν x x' u v y + H ν y x v * fourPoint ν x x' u y := by
  let p := evaluation x * evaluation x' / (evaluation y * evaluation y)
  let f := evaluation x * evaluation v / (evaluation y * evaluation u)
  have h := hν.corr_leg p f x' [u] [y,v] (by
    simp only [p, f, labels_cons, labels_nil, mul_one]
    apply Additive.ofMul.injective
    simp only [ofMul_div, ofMul_mul]
    abel)
  have h₁ : p * evaluation y / evaluation x' = evaluation x / evaluation y := by
    unfold p
    apply Additive.ofMul.injective
    simp only [ofMul_div, ofMul_mul]
    abel
  have h₂ : f * evaluation x' / evaluation y =
      evaluation x * evaluation x' / evaluation y ^ 2 * (evaluation v / evaluation u) := by
    unfold f
    apply Additive.ofMul.injective
    simp only [sq, ofMul_div, ofMul_mul]
    abel
  have h₃ : p * evaluation v / evaluation x' =
      evaluation x * evaluation v / (evaluation y * evaluation y) := by
    unfold p
    apply Additive.ofMul.injective
    simp only [ofMul_div, ofMul_mul]
    abel
  have h₄ : f * evaluation x' / evaluation v =
      evaluation x * evaluation x' / (evaluation u * evaluation y) := by
    unfold f
    apply Additive.ofMul.injective
    simp only [ofMul_div, ofMul_mul]
    abel
  simp only [legSum_cons, legSum_nil, add_zero, h₁, h₂, h₃, h₄, hν.corr_dipole] at h
  rw [H, fourPoint_swap ν y y x v]
  exact h

theorem point (hν : Active ν) (hr : 0 < r) (hK : 1 ≤ K)
    (huv : (r:ℝ) ≤ dist v u)
    (hc : twoPoint ν (x-y) ≤ K^2 * twoPoint ν (x-u))
    (hg : K^2 * (3 * factor + 1) * A ν r ≤ twoPoint ν (v-y))
    (he : H ν y x v ≤ twoPoint ν (x-y) * D) :
    A ν r * fourPoint ν x x' y y / 4 ≤
      excess ν x x' u v y + D / 4 * fourPoint ν x x' u y := by
  have hp := zero_lt_one.trans_le hK
  have hv : twoPoint ν (v-u) ≤ factor * A ν r := by
    apply Ratio.Window.point_near hν hr
    rw [dist_eq_norm] at huv
    linarith only [huv, norm_nonneg (v-u)]
  have ha := hν.A_pos hr
  have hx := hν.twoPoint_nonneg (x-u)
  have h : twoPoint ν (x-y) * (3 * twoPoint ν (v-u) + A ν r) ≤
      twoPoint ν (x-u) * twoPoint ν (v-y) := by
    have := hν.twoPoint_nonneg (v-u)
    calc
      _ ≤ K^2 * twoPoint ν (x-u) * ((3 * factor + 1) * A ν r) :=
        mul_le_mul hc (by linarith only [hv]) (by positivity) (by positivity)
      _ = twoPoint ν (x-u) * (K^2 * (3 * factor + 1) * A ν r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg hx
  have hb : twoPoint ν (x-y) * (2 * twoPoint ν (v-u) + A ν r) ≤ fourPoint ν x v y u :=
    le_trans (by linarith only [h]) (Return.Patch.determinant hν x u v y)
  have hn (i j : Site) : 0 ≤ fourPoint ν x x' i j :=
    hν.corr_nonneg (evaluation x * evaluation x' / (evaluation i * evaluation j))
  have hh : (2 * twoPoint ν (v-u) + A ν r) * fourPoint ν x x' y y ≤
      mixed ν x x' u v y + D * fourPoint ν x x' u y := by
    apply le_of_mul_le_mul_left _ (hν.twoPoint_pos (x-y))
    rw [← mul_assoc, mul_comm _ (fourPoint ν x x' y y)]
    refine (mul_le_mul_of_nonneg_left hb (hn y y)).trans ((six_point hν x x' u v y).trans ?_)
    rw [mul_add, ← mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right he (hn u y))
  unfold excess
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange
