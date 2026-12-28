module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Control
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Volume

/-! The determinant supplies the background in large-charge/gaussmark.md
(3). The reverse six-point exchange then retains the actual outer
four-point reading of xy-cft/endpoint/fusion.md (4). -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch

open Collision (State)
open Collision.Fusion Collision.Fusion.Estimate Collision.Fusion.Estimate.Triple

open NonGaussian Threshold Bridge
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open NonGaussian.Dipole NonGaussian.Bridge.Arm
open NearLeg (factor factor_pos)

variable {ν : State} {i j d : ℕ} {K C : ℝ} {x y u v : Site}

/-- Exchange one of the two positive labels at `y`. -/
theorem six_point (hν : Active ν) (o b x y : Site) :
    Charge.kernel ν (y-x) * fourPoint ν y o x b ≤
      twoPoint ν (y-x) * mixed ν y x o b +
        fourPoint ν y o x x * fourPoint ν y y x b := by
  let p := (evaluation y / evaluation x) ^ 2
  let r := evaluation y * evaluation o / (evaluation x * evaluation b)
  have h := hν.corr_leg p r y [b] [x,o] (by
    simp only [p, r, labels_cons, labels_nil, mul_one]
    apply Additive.ofMul.injective
    simp only [sq, ofMul_div, ofMul_mul]
    abel)
  have h₁ : p * evaluation x / evaluation y = evaluation y / evaluation x := by
    unfold p
    apply Additive.ofMul.injective
    simp only [sq, ofMul_div, ofMul_mul]
    abel
  have h₂ : r * evaluation y / evaluation x =
      evaluation y ^ 2 / evaluation x ^ 2 * (evaluation o / evaluation b) := by
    unfold r
    apply Additive.ofMul.injective
    simp only [sq, ofMul_div, ofMul_mul]
    abel
  have h₃ : p * evaluation o / evaluation y =
      evaluation y * evaluation o / (evaluation x * evaluation x) := by
    unfold p
    apply Additive.ofMul.injective
    simp only [sq, ofMul_div, ofMul_mul]
    abel
  have h₄ : r * evaluation y / evaluation o =
      evaluation y * evaluation y / (evaluation x * evaluation b) := by
    unfold r
    apply Additive.ofMul.injective
    simp only [ofMul_div, ofMul_mul]
    abel
  simp only [legSum_cons, legSum_nil, add_zero, h₁, h₂, h₃, h₄, hν.corr_dipole] at h
  rw [← hν.integral_kernel]
  exact h

private theorem fourPoint_kernel (hν : Active ν) (x y : Site) :
    fourPoint ν y y x x = Charge.kernel ν (y-x) := by
  rw [← hν.integral_kernel]
  simp only [fourPoint, sq, div_mul_div_comm]

private theorem determinant (hν : Active ν) (x u v y : Site) :
    twoPoint ν (x-u) * twoPoint ν (v-y) - twoPoint ν (x-y) * twoPoint ν (v-u) ≤
      fourPoint ν x v y u := by
  have h : |twoPoint ν (u-x) * twoPoint ν (y-v) - twoPoint ν (y-x) * twoPoint ν (u-v)| ≤
      fourPoint ν x v y u := by
    obtain ⟨β,hb,rfl⟩ := hν
    exact fourPoint_determinant hb.1.le x v y u
  rw [← neg_sub x u, ← neg_sub v y, ← neg_sub x y, ← neg_sub v u,
    hν.twoPoint_neg, hν.twoPoint_neg, hν.twoPoint_neg, hν.twoPoint_neg] at h
  exact (le_abs_self _).trans h

theorem background_at (ρ : Slope) (hν : Active ν) (hK : 1 ≤ K)
    (ho : Triple.OuterAt ρ ν j K) (hu : Triple.Remote j u) (hy : Triple.Remote j y)
    (huv : ((2^i:ℕ):ℝ) ≤ dist v u)
    (hg : K^2 * (3 * factor + 1) * A ν (2^i) ≤ twoPoint ν (v-y)) :
    twoPoint ν (far (2^j)-y) * (2 * twoPoint ν (v-u) + A ν (2^i)) ≤
      fourPoint ν (far (2^j)) v y u := by
  let x := far (2^j)
  have hp := zero_lt_one.trans_le hK
  have hc : twoPoint ν (x-y) ≤ K^2 * twoPoint ν (x-u) := by
    rw [sq,mul_assoc]
    exact (ho.upper y hy).trans
      (mul_le_mul_of_nonneg_left ((div_le_iff₀' hp).mp (ho.lower u hu)) hp.le)
  have hv : twoPoint ν (v-u) ≤ factor * A ν (2^i) := by
    apply Ratio.Window.point_near hν (by positivity)
    rw [dist_eq_norm] at huv
    linarith only [huv, norm_nonneg (v-u)]
  have ha := hν.A_pos (by positivity : 0 < (2:ℕ)^i)
  have hx := hν.twoPoint_nonneg (x-u)
  have h : twoPoint ν (x-y) * (3 * twoPoint ν (v-u) + A ν (2^i)) ≤
      twoPoint ν (x-u) * twoPoint ν (v-y) := by
    have := hν.twoPoint_nonneg (v-u)
    calc
      _ ≤ K^2 * twoPoint ν (x-u) * ((3 * factor + 1) * A ν (2^i)) :=
        mul_le_mul hc (by linarith only [hv]) (by positivity) (by positivity)
      _ = twoPoint ν (x-u) * (K^2 * (3 * factor + 1) * A ν (2^i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg hx
  exact le_trans (by linarith only [h]) (determinant hν x u v y)

/-- Keep the other insertion at the short scale indexed by i-d.
The bounded two-scale ratio converts its width to the unit in (4). -/
theorem error_at (ρ : Slope) (hν : Active ν) (hK : 1 ≤ K)
    (ho : Triple.OuterAt ρ ν j K) (h : GoodAt ρ ν C i j) (hij : i+2 ≤ j) (hd : d ≤ i)
    (hy : Triple.Remote j y) (hv : (2:ℝ)^(i-d) ≤ dist v y) :
    H ν y (far (2^j)) v ≤ twoPoint ν (far (2^j)-y) *
      ((K^2 * ((2:ℝ)^d)^ρ.val * C) * unit ν (2^i) (2^j)) := by
  have hp := zero_lt_one.trans_le hK
  have hw : NearLeg.width ν ρ.val (i-d) ≤
      ((2:ℝ)^d)^ρ.val * (C * unit ν (2^i) (2^j)) := by
    have he : (2:ℝ)^i / 2^(i-d) = 2^d := by
      rw [div_eq_iff (by positivity), ← pow_add, Nat.add_sub_of_le hd]
    have hw := Long.Range.dyadicWeight_scale (B ν) ρ.val (Nat.sub_le i d)
    rw [he] at hw
    exact hw.trans (mul_le_mul_of_nonneg_left (hν.width_le_unit_at h) (by positivity))
  have ha := (div_le_iff₀' hp).mp (ho.lower y hy)
  have hg := hν.twoPoint_nonneg (far (2^j)-y)
  refine (ho.one y hy (i-d) (by omega) v hv).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ha hp.le) hw
    (hν.width_pos _ _).le (by positivity)).trans_eq (by ring)

/-- Reverse the six-point exchange before dropping the ordinary endpoints. -/
theorem exchange (hν : Active ν) {a b D : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ Charge.kernel ν (x-y))
    (hg : twoPoint ν (x-y) * (2 * twoPoint ν (v-u) + a) ≤ fourPoint ν x v y u)
    (he : H ν y x v ≤ twoPoint ν (x-y) * D) :
    a * b / 4 ≤ excess ν x u v y + D / 4 * H ν x y u := by
  have hs := six_point hν v u y x
  rw [fourPoint_swap ν x v y y] at hs
  have h : (2 * twoPoint ν (v-u) + a) * Charge.kernel ν (x-y) ≤
      Dipole.mixed ν x y v u + D * H ν x y u := by
    apply le_of_mul_le_mul_left _ (hν.twoPoint_pos (x-y))
    rw [← mul_assoc, mul_comm _ (Charge.kernel ν (x-y))]
    refine (mul_le_mul_of_nonneg_left hg ((hν.kernel_pos _).le)).trans (hs.trans ?_)
    rw [mul_add, ← mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right he (hν.H_nonneg x y u))
  rw [excess, fourPoint_kernel hν]
  linarith only [h, mul_le_mul_of_nonneg_left hb ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch
