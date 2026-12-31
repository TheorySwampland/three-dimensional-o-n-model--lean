module

public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Variation
public import ONModel3D.StatisticalMechanics.Cylinder.High.Power
import Mathlib.Tactic

/-! The return kernel of the doubled period is the third power of the
short return kernel. Its squared norm is at most the cube of the original
partition. The partition ratio therefore bounds the full segment error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass

open MeasureTheory Filter
open FixedCenter.Large.Cylinder
open scoped Topology

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y]
  {μ : Measure Y} [IsProbabilityMeasure μ] {K : C(Y × Y, ℝ)} {m n : ℕ}

variable {Z W I : ℝ}

omit [T2Space Y] in
private theorem square_ratio (A B : C(Y × Y, ℝ))
    (hZ : 0 < Z) (hW : 0 < W) (ha : square μ A = Z) (hb : square μ B ≤ Z^3)
    (hab : (∫ p, A p * B p ∂μ.prod μ) = W) :
    Z * (∫ p, (A p / Z - B p / W)^2 ∂μ.prod μ) ≤ (Z^2 / W)^2 - 1 := by
  have ia := (integrable_of_continuous (μ.prod μ) (A.continuous.fun_pow 2)).div_const (Z^2)
  have ib := (integrable_of_continuous (μ.prod μ) (B.continuous.fun_pow 2)).div_const (W^2)
  have iab := (integrable_of_continuous (μ.prod μ)
    (A.continuous.fun_mul B.continuous)).const_mul (2 / (Z*W))
  have he : (fun p => (A p / Z - B p / W)^2) =
      fun p => (A p)^2 / Z^2 - 2 / (Z*W) * (A p * B p) + (B p)^2 / W^2 := by
    funext p
    ring
  rw [he, integral_add (ia.sub' iab) ib, integral_sub ia iab, integral_const_mul,
    integral_div, integral_div, square_prod, square_prod, ha, hab]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right hb
    (sq_nonneg W))) hZ.le).trans_eq ?_
  field_simp
  ring

private theorem log_ratio (hZ : 0 < Z) (hW : 0 < W)
    (hd : |Real.log W - 2 * Real.log Z| ≤ 2 * I) (hs : 4 * I ≤ 1) :
    (Z^2 / W)^2 - 1 ≤ 8 * I := by
  have hI : 0 ≤ I := by linarith only [(abs_nonneg _).trans hd]
  have he : (Z^2 / W)^2 ≤ Real.exp (4*I) := by
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp,
      Real.log_pow, Real.log_div (by positivity) hW.ne', Real.log_pow]
    norm_num
    linarith only [(abs_le.mp hd).1]
  have ht : |4 * I| = 4 * I := abs_of_nonneg (by positivity)
  have hh := Real.abs_exp_sub_one_le (ht.le.trans hs)
  rw [ht] at hh
  linarith only [he, (abs_le.mp hh).2]

theorem segment_bound (hK : ∀ z, 0 < K z)
    {F : (Fin (m+2) → Y) → ℝ} (hF : Continuous F) (hb : ∀ s, |F s| ≤ 1)
    (hZ : 0 < Z) (hW : 0 < W) (ha : square μ (power μ K m) = Z)
    (hw : segment μ K (m+1) (power μ (power μ K m) 2) (fun _ => 1) = W)
    (hd : |Real.log W - 2 * Real.log Z| ≤ 2 * I) (hs : 4 * I ≤ 1) :
    (segment μ K (m+1) (power μ K m) F / Z -
      segment μ K (m+1) (power μ (power μ K m) 2) F / W)^2 ≤ 8 * I := by
  rw [segment_one] at hw
  have ht := segment_variation (μ := μ) hK hF hb (power μ K m) (power μ (power μ K m) 2) Z W
  rw [ha] at ht
  have hp := High.square_power μ (power μ K m) 2
  rw [ha] at hp
  exact ht.trans ((square_ratio _ _ hZ hW ha hp hw).trans (log_ratio hZ hW hd hs))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass
end
