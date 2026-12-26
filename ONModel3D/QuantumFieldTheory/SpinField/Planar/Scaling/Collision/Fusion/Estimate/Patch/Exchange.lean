module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Control
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Volume

/-! The determinant supplies the background in large-charge/gaussmark.md
(3). The reverse six-point exchange then retains the actual outer
four-point reading of xy-cft/endpoint/fusion.md (4). -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Patch

open NonGaussian Threshold Bridge
open StatisticalMechanics (free_unique)
open NearLeg (factor factor_pos)

variable {ν : State} {i j d : ℕ} {K C : ℝ} {x y u v : Site}

private theorem determinant (hν : IsFreeBoundaryState betaChi ν) (x u v y : Site) :
    twoPoint ν (x-u) * twoPoint ν (v-y) - twoPoint ν (x-y) * twoPoint ν (v-u) ≤
      fourPoint ν x v y u := by
  have h : |twoPoint ν (u-x) * twoPoint ν (y-v) - twoPoint ν (y-x) * twoPoint ν (u-v)| ≤
      fourPoint ν x v y u := by
    rw [free_unique hν free_at_chi]
    exact fourPoint_determinant betaChi_pos.le x v y u
  rw [← neg_sub x u, ← neg_sub v y, ← neg_sub x y, ← neg_sub v u,
    twoPoint_neg hν, twoPoint_neg hν, twoPoint_neg hν, twoPoint_neg hν] at h
  exact (le_abs_self _).trans h

theorem background_at (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν) (hK : 1 ≤ K)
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
    apply NearLeg.point_near hν (by positivity)
    rw [dist_eq_norm] at huv
    linarith only [huv, norm_nonneg (v-u)]
  have ha := A_pos hν (by positivity : 0 < (2:ℕ)^i)
  have hx := twoPoint_nonneg hν (x-u)
  have h : twoPoint ν (x-y) * (3 * twoPoint ν (v-u) + A ν (2^i)) ≤
      twoPoint ν (x-u) * twoPoint ν (v-y) := by
    have := twoPoint_nonneg hν (v-u)
    calc
      _ ≤ K^2 * twoPoint ν (x-u) * ((3 * factor + 1) * A ν (2^i)) :=
        mul_le_mul hc (by linarith only [hv]) (by positivity) (by positivity)
      _ = twoPoint ν (x-u) * (K^2 * (3 * factor + 1) * A ν (2^i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg hx
  exact le_trans (by linarith only [h]) (determinant hν x u v y)

/-- Keep the other insertion at the short scale indexed by i-d.
The bounded two-scale ratio converts its width to the unit in (4). -/
theorem error_at (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν) (hK : 1 ≤ K)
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
    exact hw.trans (mul_le_mul_of_nonneg_left (width_le_unit_at hν h) (by positivity))
  have ha := (div_le_iff₀' hp).mp (ho.lower y hy)
  have hg := twoPoint_nonneg hν (far (2^j)-y)
  refine (ho.one y hy (i-d) (by omega) v hv).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ha hp.le) hw
    (NearLeg.width_pos hν _ _).le (by positivity)).trans_eq (by ring)

/-- Reverse the six-point exchange before dropping the ordinary endpoints. -/
theorem exchange (hν : IsFreeBoundaryState betaChi ν) {a b D : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ Charge.kernel ν (x-y))
    (hg : twoPoint ν (x-y) * (2 * twoPoint ν (v-u) + a) ≤ fourPoint ν x v y u)
    (he : H ν y x v ≤ twoPoint ν (x-y) * D) :
    a * b / 4 ≤ excess ν x u v y + D / 4 * H ν x y u := by
  have hs := ResidencePower.six_point hν v u y x
  rw [fourPoint_swap ν x v y y] at hs
  have h : (2 * twoPoint ν (v-u) + a) * Charge.kernel ν (x-y) ≤
      Dipole.mixed ν x y v u + D * H ν x y u := by
    apply le_of_mul_le_mul_left _ (twoPoint_pos hν (x-y))
    rw [← mul_assoc, mul_comm _ (Charge.kernel ν (x-y))]
    refine (mul_le_mul_of_nonneg_left hg (Charge.kernel_nonneg hν _)).trans (hs.trans ?_)
    rw [mul_add, ← mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right he (H_nonneg hν x y u))
  rw [excess, ResidencePower.fourPoint_kernel hν]
  linarith only [h, mul_le_mul_of_nonneg_left hb ha]

theorem background (hν : IsFreeBoundaryState betaChi ν) (hK : 1 ≤ K)
    (ho : Triple.Outer ν j K) (hu : Triple.Remote j u) (hy : Triple.Remote j y)
    (huv : ((2^i:ℕ):ℝ) ≤ dist v u)
    (hg : K^2 * (3 * factor + 1) * A ν (2^i) ≤ twoPoint ν (v-y)) :
    twoPoint ν (far (2^j)-y) * (2 * twoPoint ν (v-u) + A ν (2^i)) ≤
      fourPoint ν (far (2^j)) v y u :=
  background_at Slope.base hν hK ho.at_base hu hy huv hg

theorem error (hν : IsFreeBoundaryState betaChi ν) (hK : 1 ≤ K)
    (ho : Triple.Outer ν j K) (h : Good ν C i j) (hij : i+2 ≤ j) (hd : d ≤ i)
    (hy : Triple.Remote j y) (hv : (2:ℝ)^(i-d) ≤ dist v y) :
    H ν y (far (2^j)) v ≤ twoPoint ν (far (2^j)-y) *
      ((K^2 * ((2:ℝ)^d)^(7/4:ℝ) * C) * unit ν (2^i) (2^j)) :=
  error_at Slope.base hν hK ho.at_base h.at_base hij hd hy hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Patch
