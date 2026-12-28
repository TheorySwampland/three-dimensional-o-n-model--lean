module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Edge

/-! # Geometric decay across a fixed radial gap -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {Δ : ℝ} {x y z : Point 2}

private theorem radial_triangle (x y : Point 2) :
    radius x ≤ radius (x - y) + radius y := by
  have he (u : Point 2) : radius u = ‖WithLp.toLp 2 u‖ := by
    simp [radius, EuclideanSpace.norm_eq]
  simp only [he, WithLp.toLp_sub]
  exact norm_le_norm_sub_add _ _

theorem edge_ratio (hd : 0 < Δ) (hx : x ≠ 0) (hy : radius y ≤ radius x / 2) :
    edge Δ x y ≤ cost Δ * (mass Δ y / mass Δ x) := by
  have hx' := radius_pos hx
  have hu := mass_pos Δ hx
  have hD : radius x / 2 ≤ radius (x-y) := by linarith only [hy, radial_triangle x y]
  have he := Real.rpow_le_rpow_of_nonpos (half_pos hx') hD
    (show -2*Δ ≤ 0 by linarith)
  rw [neg_mul, Real.rpow_neg (show 0 ≤ radius (x-y) from Real.sqrt_nonneg _),
    Real.rpow_neg (half_pos hx').le, Real.div_rpow hx'.le (by norm_num : (0:ℝ) ≤ 2),
    ← mass_sq Δ x] at he
  rw [edge, neg_mul, Real.rpow_neg (show 0 ≤ radius (x-y) from Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left he (mul_nonneg hu.le (mass_nonneg _ _))).trans_eq ?_
  unfold cost
  rw [inv_div]
  field_simp

def shrink : ℝ := 1/4

theorem shrink_pos : 0 < shrink := by norm_num [shrink]

theorem shrink_le : shrink ≤ 1 := by norm_num [shrink]

theorem shrink_decay (hd : 1/2 < Δ) : shrink ^ Δ ≤ 1/2 := by
  refine (Real.rpow_le_rpow_of_exponent_ge shrink_pos shrink_le hd.le).trans_eq ?_
  rw [← Real.sqrt_eq_rpow, show shrink = (1/2:ℝ)^2 by norm_num [shrink],
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)]

theorem z_ne (hz : radius z = 1/2) : z ≠ 0 := by
  rintro rfl
  norm_num [radius] at hz

theorem edge_shrink (hd : 0 < Δ) (hz : radius z = 1/2) (hx : radius x < 1) :
    edge Δ z (shrink • x) ≤ cost Δ * mass Δ x := by
  have hs : radius (shrink • x) ≤ radius z / 2 := by
    rw [radius_smul shrink_pos.le, hz]
    unfold shrink
    linarith
  refine (edge_ratio hd (z_ne hz) hs).trans
    (mul_le_mul_of_nonneg_left ?_ (cost_pos Δ).le)
  rw [div_le_iff₀ (mass_pos Δ (z_ne hz)), mass_scale Δ shrink_pos, mul_comm (mass Δ x)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow shrink_pos.le
    (by rw [hz]; norm_num [shrink] : shrink ≤ radius z) hd.le) (mass_nonneg _ _)

theorem edge_cross (hd : 0 < Δ) (hx : x ≠ 0) (hx' : radius x ≤ 1/2) (hy : radius y ≤ 1/2) :
    edge Δ (inversion x) y ≤ cost Δ * (mass Δ x * mass Δ y) := by
  have hl : 1 ≤ radius (inversion x) := by
    rw [inv_radius hx]
    exact (one_le_inv₀ (radius_pos hx)).mpr (by linarith)
  refine (edge_ratio hd (inv_ne hx) (by linarith : radius y ≤ _)).trans_eq ?_
  rw [mass_inv Δ hx, div_inv_eq_mul, mul_comm (mass Δ y)]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer
end
