module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Slow

/-! # Rounding the inverse lattice spacing inside a slowly varying unit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

/-- The nearest-integer convention incurs at most half a cell of error. -/
theorem resolution_error (a : Spacing) : |1 - a.val * resolution a| ≤ a.val / 2 := by
  have h : (-1 : ℝ) < (round a.val⁻¹ : ℤ) := by
    linarith [sub_half_lt_round a.val⁻¹, inv_pos.mpr (show 0 < a.val from a.property)]
  have hz : 0 ≤ round a.val⁻¹ := by
    have : (-1 : ℤ) < round a.val⁻¹ := by exact_mod_cast h
    omega
  have he := mul_le_mul_of_nonneg_left (abs_sub_round a.val⁻¹) a.property.le
  nth_rw 1 [← abs_of_pos a.property] at he
  rw [← abs_mul, mul_sub, mul_inv_cancel₀ a.property.ne', mul_one_div] at he
  rw [resolution, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hz]
  exact he

theorem tendsto_resolution_product {ι : Type*} {l : Filter ι} {a : ι → Spacing}
    (ha : Tendsto (fun i => (a i).val) l (𝓝 0)) :
    Tendsto (fun i => (a i).val * resolution (a i)) l (𝓝 1) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hz := ha.div_const (2 : ℝ)
  rw [zero_div] at hz
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => by
    rw [dist_comm, Real.dist_eq]
    exact resolution_error (a i)) hz

/-- A fixed physical ratio yields the corresponding reciprocal ratio of
the rounded integer resolution and stencil width. -/
theorem tendsto_resolution_ratio (t : Spacing) :
    Tendsto (fun R : ℕ+ => (resolution (ratioMesh t R) : ℝ) / R.val) atTop (𝓝 t.val⁻¹) := by
  have ht := (tendsto_resolution_product (ratioMesh_vanishing t)).div_const t.val
  rw [one_div] at ht
  refine ht.congr fun R => ?_
  rw [ratioMesh, mul_assoc, mul_div_cancel_left₀ _ t.property.ne', div_eq_inv_mul]

/-- A positive limiting width ratio suffices, including nonintegral ratios.
Uniformity in the definition of slow variation allows both indices to move. -/
theorem tendsto_slow_ratio {w : ℕ → ℝ} (hw : Slow w) {ι : Type*} {l : Filter ι}
    {n m : ι → ℕ} (hn : Tendsto n l atTop) {b : ℝ} (hb : 0 < b)
    (hm : Tendsto (fun i => (m i : ℝ) / n i) l (𝓝 b)) :
    Tendsto (fun i => w (m i) / w (n i)) l (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hu := hw (b / 2) (b + 1) (half_pos hb) (by linarith) ε hε
  filter_upwards [hn.eventually hu, hn.eventually (eventually_gt_atTop 0),
    hm.eventually_const_le (half_lt_self hb), hm.eventually_le_const (lt_add_one b)]
    with i hi hn' hl hr
  have hn'' : 0 < (n i : ℝ) := Nat.cast_pos.mpr hn'
  rw [Real.dist_eq]
  exact hi _ ((le_div_iff₀ hn'').mp hl) ((div_le_iff₀ hn'').mp hr)

/-- The stencil factor and the rounded inverse-mesh factor have ratio one. -/
theorem tendsto_factor_ratio {w : ℕ → ℝ} (hw : Slow w) (t : Spacing) :
    Tendsto (fun R : ℕ+ => w R.val / w (resolution (ratioMesh t R))) atTop (𝓝 1) := by
  simpa only [inv_div_inv] using tendsto_slow_ratio hw.inv tendsto_PNat_val_atTop_atTop
    (inv_pos.mpr t.property) (tendsto_resolution_ratio t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
