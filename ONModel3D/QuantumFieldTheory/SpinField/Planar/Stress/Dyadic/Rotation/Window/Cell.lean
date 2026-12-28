module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Definition

/-! # Symmetric cell representatives -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

theorem nearest_error (s : ℝ) : |(nearest s : ℝ) - s| ≤ 1/2 := by
  rw [abs_le, nearest]
  split
  · rw [Int.cast_neg]
    constructor <;> linarith only [Int.floor_le (-s + 1/2), Int.lt_floor_add_one (-s + 1/2)]
  · constructor <;> linarith only [Int.floor_le (s + 1/2), Int.lt_floor_add_one (s + 1/2)]

@[simp] theorem nearest_neg (s : ℝ) : nearest (-s) = -nearest s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · simp [nearest, hs, not_lt.mpr (neg_nonneg.mpr hs.le)]
  · norm_num [nearest]
  · simp [nearest, hs.not_gt, neg_neg_of_pos hs]

theorem nearest_eq {s : ℝ} {z : ℤ} (hz : |s - z| < 1/2) : nearest s = z := by
  have h : |((nearest s - z : ℤ) : ℝ)| < 1 := by
    rw [Int.cast_sub, abs_lt]
    constructor <;> linarith only [abs_le.mp (nearest_error s), abs_lt.mp hz]
  have ht : |nearest s - z| < 1 := by exact_mod_cast h
  rw [abs_lt] at ht
  omega

theorem measurable_nearest : Measurable nearest := by
  unfold nearest
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_id.neg.add_const _).floor.neg (measurable_id.add_const _).floor

theorem measurable_site (R : ℝ) : Measurable (site R) :=
  Measurable.of_eval fun i => measurable_nearest.comp
    ((measurable_const (a := R)).mul (measurable_pi_apply i (X := fun _ : Fin 3 => ℝ)))

theorem site_error (R : ℝ) (x : Point 2) (i : Fin 3) :
    |(site R x i : ℝ) - R * x i| ≤ 1/2 := nearest_error _

theorem site_gap {R : ℝ} (hR : 0 < R) (x y : Point 2) :
    ‖x - y‖ ≤ R⁻¹ * (‖site R x - site R y‖ + 1) := by
  rw [le_inv_mul_iff₀ hR, ← Real.norm_of_nonneg hR.le, ← norm_smul, Real.norm_of_nonneg hR.le]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hc := norm_le_pi_norm (site R x - site R y) i
  rw [Pi.sub_apply, Int.norm_eq_abs, Int.cast_sub, abs_le] at hc
  rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [abs_le.mp (site_error R x i), abs_le.mp (site_error R y i), hc]

theorem measurable_pointMoment (ν : Law) (R : ℝ) {n : ℕ} (l : Fin n → Fin 2) :
    Measurable (pointMoment ν R l) := by
  exact measurable_const.mul ((measurable_of_countable (spinMoment ν l)).comp
    (Measurable.of_eval fun i => (measurable_site R).comp (measurable_pi_apply i)))

theorem magneticUnit_nonneg (ν : Law) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ magneticUnit ν R := by
  unfold magneticUnit Grid.normalization
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
