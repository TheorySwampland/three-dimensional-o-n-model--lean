module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Increment.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Terminal

/-! Express the distance to the outer boundary and the number of
possible stress sites in units of the reciprocal integer mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Increment

open Critical NonGaussian Filter Stress.Fixed.Construction
open Equator.Peak.Wall (terminal)
open Common.Stokes (predictionRadius)
open Speed (spacing error)
open Thermal.Dose.Transport (magnet magnet_pos)
open Response (mesh mesh_val)
open Mesh (Parameters)

variable {ν : Mesh.Grid.Law} {α κ ξ σ : ℝ}

theorem dimension (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let u := error ξ t ^ σ
      let M := horizon (spacing t) u
      0 < n ∧ (mesh n).val * M ≤ 80/u^2 ∧
        (M:ℝ) ≤ n * (80/u^2) ∧
        ((box M).card:ℝ) ≤ (n:ℝ)^3 * (240/u^2)^3 := by
  filter_upwards [eventually_sizes hξ hξ₁ hσ zero_lt_one le_rfl,
    eventually_ge_atTop (0:ℝ)] with t hs ht
  intro n u M
  have hn : 0 < n := Ward.Stream.terminal_pos ht
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hm : (mesh n).val * M ≤ 80/u^2 := by
    refine (mul_le_mul_of_nonneg_right (Interpolation.reciprocal ht).2.1
      (Nat.cast_nonneg _)).trans ?_
    rw [mul_assoc,show (80:ℝ)/u^2 = 2 * (40/u^2) by ring]
    exact mul_le_mul_of_nonneg_left hs.horizon_bounds.2 (by norm_num)
  refine ⟨hn,hm,?_,?_⟩
  · rwa [mesh_val hn,inv_mul_le_iff₀ hn'] at hm
  have hc := Common.Stokes.root_volume ht hs
  rw [mesh_val hn,inv_pow,inv_mul_le_iff₀ (pow_pos hn' _)] at hc
  exact hc

theorem multiply {C A D X Y : ℝ} (hC : 0 < C) (hA : 0 ≤ A)
    (m : ℕ) (h : X ≤ D * Y) :
    C * A^m * X ≤ C * D * A^m * Y :=
  (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C * A^m)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Increment
