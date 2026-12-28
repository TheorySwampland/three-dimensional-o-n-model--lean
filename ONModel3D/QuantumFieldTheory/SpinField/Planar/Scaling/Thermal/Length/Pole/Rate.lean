module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire

/-! A step of size D can move the centre by at most D. A bound on
the axial correlation after k such steps gives the mass inequality.
The one extra step in the observation distance keeps the destination
strictly outside every intervening cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole

open Filter StatisticalMechanics.PhaseDiagram NonGaussian
open Critical.Drop (axial)
open scoped Topology

theorem rate_bound {β r : ℝ} {D : ℕ} (hβ : β ∈ Set.Ioc 0 betaChi) (hr : 0 < r)
    (hD : 1 ≤ D) (h : ∀ k : ℕ, axial (XY.freeState β) ((k+1)*D) ≤ r^k) :
    Real.exp (-(D:ℝ) * m β) ≤ r := by
  let d (k : ℕ) := (k+1)*D
  have hd : Tendsto d atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ hD)) tendsto_id
  have hv : Tendsto (fun k : ℕ => (d k : ℝ) / k) atTop (𝓝 (D:ℝ)) := by
    have ht : Tendsto (fun k : ℕ => (1:ℝ) / k) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    rw [← one_mul (D : ℝ), ← add_zero (1:ℝ)]
    refine ((ht.const_add 1).mul_const (D:ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [d, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    field_simp
  have ht := ((tendsto_m hβ).comp hd).mul hv
  have hl : -Real.log r ≤ m β * D := by
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hlog := Real.log_le_log (free_axial_pos hβ.1 (d k)) (h k)
    rw [Real.log_pow] at hlog
    have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
    have hd' : (0:ℝ) < d k := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hD)
    change -Real.log r ≤ -Real.log (axial (XY.freeState β) (d k)) / (d k : ℝ) *
      ((d k : ℝ) / k)
    rw [← mul_div_assoc, div_mul_cancel₀ _ hd'.ne', le_div_iff₀ hk', neg_mul, mul_comm]
    exact neg_le_neg hlog
  rw [← Real.log_le_log_iff (Real.exp_pos _) hr, Real.log_exp]
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole
