module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Diameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Chord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic

/-! At equal radial widths the disconnected part is the constant
vacuum coefficient squared. Each remaining Wick term has two cross
legs of length at least (2r)⁻¹. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Inversion MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open scoped Topology

namespace Shear

variable {K : Kernel 2} {Δ h : ℝ}

private theorem cross_leg (hΔ : 0 < Δ) (hh : 0 < h) (h1 : h ≤ 1 / 4)
    {x y : Point 2} (hx : radius x = h⁻¹) (hy : radius y = h) :
    power Δ x y ≤ (2 * h) ^ (2 * Δ) := by
  have hc := Fixed.Shell.Plane.radius_sub x y
  rw [hx, hy] at hc
  have hd : (2 * h)⁻¹ ≤ radius (x - y) := by
    have he : (2 * h)⁻¹ ≤ h⁻¹ - h := by
      field_simp
      nlinarith
    linarith
  have hp := Real.rpow_le_rpow_of_nonpos (by positivity) hd (by
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-2 : ℝ) ≤ 0) hΔ.le)
  rw [Real.inv_rpow (by positivity), neg_mul, Real.rpow_neg (by positivity : 0 ≤ 2 * h),
    inv_inv] at hp
  rw [power, neg_mul]
  exact hp

private theorem leg_nonneg (Δ : ℝ) (x y : Point 2) : 0 ≤ power Δ x y :=
  Real.rpow_nonneg (Real.sqrt_nonneg _) _

private theorem chord_sub (hΔ : 0 < Δ) (hw : Wick K Δ)
    (hh : 0 < h) (h1 : h ≤ 1 / 4) (u v : Direction) (l : Fin 4 → Fin 2) :
    K 4 l ![h⁻¹ • u.val, -(h⁻¹ • u.val), h • v.val, -(h • v.val)] -
      ((2 : ℝ) ^ (-2 * Δ)) ^ 2 ≤
        2 * (2 : ℝ) ^ (4 * Δ) * h ^ (4 * Δ) := by
  let x := h⁻¹ • u.val
  let y := h • v.val
  have hx : radius x = h⁻¹ := by simp only [x, radius_smul (inv_pos.mpr hh).le, u.property, mul_one]
  have hy : radius y = h := by simp only [y, radius_smul hh.le, v.property, mul_one]
  have hx' : radius (-x) = h⁻¹ := (radius_neg x).trans hx
  have hy' : radius (-y) = h := (radius_neg y).trans hy
  have he : power Δ x (-x) * power Δ y (-y) = ((2 : ℝ) ^ (-2 * Δ)) ^ 2 := by
    rw [power, power, radius_antipodal, radius_antipodal, hx, hy, ← Real.mul_rpow
      (by positivity) (by positivity), show (2 * h⁻¹ * (2 * h)) = 2 * 2 by field_simp,
      Real.mul_rpow (by norm_num) (by norm_num), sq]
  have hsub := wick_sub hw l x (-x) y (-y) (shell_distinct hh (by linarith) u v)
  rw [he] at hsub
  refine hsub.trans ?_
  have hpow : ((2 * h) ^ (2 * Δ)) ^ 2 = (2 : ℝ) ^ (4 * Δ) * h ^ (4 * Δ) := by
    rw [sq, ← Real.rpow_add (by positivity), show 2 * Δ + 2 * Δ = 4 * Δ by ring,
      Real.mul_rpow (by norm_num) hh.le]
  rw [mul_assoc, ← hpow, two_mul, sq]
  exact add_le_add
    (mul_le_mul (cross_leg hΔ hh h1 hx hy) (cross_leg hΔ hh h1 hx' hy')
      (leg_nonneg _ _ _) (by positivity))
    (mul_le_mul (cross_leg hΔ hh h1 hx hy') (cross_leg hΔ hh h1 hx' hy)
      (leg_nonneg _ _ _) (by positivity))

theorem shell_upper (hΔ : 0 < Δ) (hw : Wick K Δ)
    (hh : 0 < h) (h1 : h ≤ 1 / 4) (u v : Direction) :
    shellPair K h u.val v.val - shellMean Δ ^ 2 ≤
      8 * (2 : ℝ) ^ (4 * Δ) * h ^ (4 * Δ) := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) =>
    Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) =>
      chord_sub hΔ hw hh h1 u v ![i,i,j,j]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hs
  unfold shellPair shellMean
  convert hs using 1
  · exact congrArg (_ - ·) (show (2 * (2 : ℝ) ^ (-2 * Δ)) ^ 2 =
      2 * (2 * ((2 : ℝ) ^ (-2 * Δ)) ^ 2) by ring)
  · ring

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)}

/-- The centered radial norm squared has the two-crossing exponent. -/
theorem shell_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hs : IsConformalScalingLimit ν S z μ M W K Δ)
    (hh : 0 < h) (h1 : h ≤ 1 / 4) (u : Direction) :
    0 ≤ shellExcess K Δ h u.val ∧
    shellExcess K Δ h u.val ≤ 8 * (2 : ℝ) ^ (4 * Δ) * h ^ (4 * Δ) :=
  ⟨shell_nonneg (magneticExtension_conformal hν hS hs)
      (fun n l x _ => congrFun (magneticExtension_spin K n l) x)
      (empty_kernel hs.moments) hs.normalization hh (by linarith) u,
    shell_upper (by linarith [hs.lower]) (fun l _ hx => Fixed.Shell.four_wick hν hS hs l hx)
      hh h1 u u⟩

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
