module

public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Scale
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! The transverse Gaussian mass and the sphere-area constant in the heat trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart

open MeasureTheory Set Filter Rotor
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+}

open FixedCenter.Large.Radial

theorem norm_pack_sq (y : Field N) : ‖pack (y, 1)‖ ^ 2 = 1 + ∑ i, y i ^ 2 := by
  let _ : Unique {i : Fin N // ¬0 < i} :=
    ⟨⟨⟨0, lt_irrefl _⟩⟩, fun i => Subtype.ext (le_antisymm (le_of_not_gt i.property)
      (Fin.zero_le _))⟩
  rw [EuclideanSpace.norm_sq_eq, ← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < i),
    Fintype.sum_unique (ι := {i : Fin N // ¬0 < i}), add_comm]
  change ‖pack (y, 1) 0‖ ^ 2 + (∑ i : Axis N, ‖pack (y, 1) i‖ ^ 2) = _
  simp [pack_zero, pack_axis]


variable {b : ℝ}

theorem integral_gaussian (N : ℕ+) (hb : 0 < b) :
    (∫ a : Field N, Real.exp (-b * ∑ i, a i ^ 2)) = (Real.pi / b) ^ Shape.d N := by
  simp only [Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod (fun (_ : Axis N) (x : ℝ) => Real.exp (-b * x ^ 2))]
  simp only [_root_.integral_gaussian, Finset.prod_const, Finset.card_univ, card_axis]
  exact Shape.sqrt_pow N (by positivity)

theorem integrable_gaussian (N : ℕ+) (hb : 0 < b) :
    Integrable (fun a : Field N => Real.exp (-b * ∑ i, a i ^ 2)) := by
  by_contra h
  have he := integral_gaussian N hb
  rw [integral_undef h] at he
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne he

theorem area_eq (N : ℕ+) :
    area N = 2 * Real.sqrt Real.pi ^ N.val / Real.Gamma (N.val / 2 : ℝ) := by
  have hN := Shape.width_pos N
  have hG := Real.Gamma_pos_of_pos (half_pos hN)
  rw [area, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball, Fintype.card_fin,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    finrank_euclideanSpace, Fintype.card_fin, Real.Gamma_add_one (half_pos hN).ne',
    ENNReal.toReal_ofReal (by positivity)]
  field_simp

theorem area_mul_cN (N : ℕ+) : area N * Shape.cN N = (2 * Real.pi) ^ Shape.d N := by
  have h₁ : (2:ℝ) ^ Shape.d N = 2 ^ (((N.val:ℝ) - 3) / 2) * 2 := by
    rw [← Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0), Shape.d]
    congr 1
    ring
  have h₂ : Real.sqrt Real.pi ^ N.val = Real.pi ^ Shape.d N * Real.sqrt Real.pi := by
    rw [← Shape.sqrt_pow N Real.pi_pos.le, ← pow_succ, Nat.sub_add_cancel N.pos]
  have hG := Real.Gamma_pos_of_pos (half_pos (Shape.width_pos N))
  rw [area_eq, Shape.cN, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) Real.pi_pos.le, h₁, h₂]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart
end
