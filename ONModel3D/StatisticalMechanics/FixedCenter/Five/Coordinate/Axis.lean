module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Weight
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Integrating the reciprocal cutoff maps the open radius interval onto
the real axis. Comparison with a logarithm controls the two ends. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate

open MeasureTheory Set Real

def axis (b d x : ℝ) : ℝ := ∫ t in (d / 2)..x, (phi b d t)⁻¹

variable {b d x y : ℝ}

@[simp] theorem axis_half (b d : ℝ) : axis b d (d / 2) = 0 :=
  intervalIntegral.integral_same

theorem phi_reflect (b d x : ℝ) : phi b d (d - x) = phi b d x := by
  rw [phi, sub_sub_cancel, mul_comm, phi]

theorem axis_reflect (b d x : ℝ) : axis b d (d - x) = -axis b d x := by
  have h := intervalIntegral.integral_comp_sub_left (a := d / 2) (b := x)
    (fun t => (phi b d t)⁻¹) d
  simp only [phi_reflect, show d - d / 2 = d / 2 by ring] at h
  rw [axis, axis, h, intervalIntegral.integral_symm]

theorem half_mem (hd : 0 < d) : d / 2 ∈ Ioo 0 d := ⟨half_pos hd, half_lt_self hd⟩

theorem hasDerivAt_axis (hb : 0 < b) (hx : x ∈ Ioo 0 d) :
    HasDerivAt (axis b d) (phi b d x)⁻¹ x := by
  have hc (t : ℝ) (ht : t ∈ Ioo 0 d) : ContinuousAt (fun t => (phi b d t)⁻¹) t :=
    (continuous_phi b d).continuousAt.inv₀ (phi_pos hb ht).ne'
  have hsub := ordConnected_Ioo.uIcc_subset (half_mem (hx.1.trans hx.2)) hx
  have hi : IntervalIntegrable (fun t => (phi b d t)⁻¹) volume (d / 2) x :=
    ContinuousOn.intervalIntegrable fun t ht => (hc t (hsub ht)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hc x hx) (hc x hx)

theorem continuousOn_axis (hb : 0 < b) : ContinuousOn (axis b d) (Ioo 0 d) :=
  fun _ hx => (hasDerivAt_axis hb hx).continuousAt.continuousWithinAt

theorem strictMonoOn_axis (hb : 0 < b) : StrictMonoOn (axis b d) (Ioo 0 d) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (continuousOn_axis hb)
  intro t ht
  rw [(hasDerivAt_axis hb (interior_subset ht)).deriv]
  exact inv_pos.mpr (phi_pos hb (interior_subset ht))

theorem axis_sub_le (hb : 0 < b) (hx : x ∈ Ioo 0 d) (hy : y ∈ Ioo 0 d) (h : x ≤ y) :
    y - x ≤ axis b d y - axis b d x := by
  have hd (t : ℝ) (ht : t ∈ Ioo 0 d) :
      HasDerivAt (fun r => axis b d r - r) ((phi b d t)⁻¹ - 1) t :=
    (hasDerivAt_axis hb ht).sub (hasDerivAt_id' t)
  have hm : MonotoneOn (fun r => axis b d r - r) (Ioo 0 d) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' := interior_subset ht
    rw [(hd t ht').deriv]
    exact sub_nonneg.mpr ((one_le_inv₀ (phi_pos hb ht')).mpr (phi_le_one hb (Ioo_subset_Icc_self ht')))
  have hh := hm hx hy h
  dsimp only at hh
  linarith

private theorem axis_sub_log_mono (hb : 0 < b) :
    MonotoneOn (fun r => axis b d r - b / 2 * log r) (Ioo 0 d) := by
  have hd (t : ℝ) (ht : t ∈ Ioo 0 d) :
      HasDerivAt (fun r => axis b d r - b / 2 * log r) ((phi b d t)⁻¹ - b / 2 * t⁻¹) t :=
    (hasDerivAt_axis hb ht).sub ((Real.hasDerivAt_log ht.1.ne').const_mul _)
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  have ht' := interior_subset ht
  rw [(hd t ht').deriv, sub_nonneg]
  have hp := phi_pos hb ht'
  have h₀ := ht'.1
  have he := phi_le_left_mul hb (Ioo_subset_Icc_self ht')
  field_simp at he ⊢
  linarith

theorem axis_le_log (hb : 0 < b) (hx : x ∈ Ioo 0 d) (h : x ≤ d / 2) :
    axis b d x ≤ b / 2 * (log x - log (d / 2)) := by
  have he := axis_sub_log_mono hb hx (half_mem (hx.1.trans hx.2)) h
  dsimp only at he
  rw [axis_half] at he
  linarith

private theorem exists_axis_le (hb : 0 < b) (hd : 0 < d) (z : ℝ) :
    ∃ x ∈ Ioo 0 d, x ≤ d / 2 ∧ axis b d x ≤ z := by
  let x := min (d / 2) (exp (log (d / 2) + z / (b / 2)))
  have h₀ : 0 < x := lt_min (half_pos hd) (Real.exp_pos _)
  have h : x ≤ d / 2 := min_le_left _ _
  have hx : x ∈ Ioo 0 d := ⟨h₀, h.trans_lt (half_lt_self hd)⟩
  refine ⟨x, hx, h, (axis_le_log hb hx h).trans ?_⟩
  have he : log x ≤ log (d / 2) + z / (b / 2) :=
    (Real.log_le_iff_le_exp h₀).mpr (min_le_right _ _)
  rw [mul_comm, ← le_div_iff₀ (half_pos hb)]
  linarith

theorem exists_axis_eq (hb : 0 < b) (hd : 0 < d) (z : ℝ) :
    ∃ x ∈ Ioo 0 d, axis b d x = z := by
  obtain ⟨x, hx, hx', hl⟩ := exists_axis_le hb hd z
  obtain ⟨y, hy, hy', hr⟩ := exists_axis_le hb hd (-z)
  have hxy : x ≤ d - y := by linarith
  have hs : Icc x (d - y) ⊆ Ioo 0 d := Icc_subset_Ioo hx.1 (sub_lt_self _ hy.1)
  have hz : z ∈ Icc (axis b d x) (axis b d (d - y)) := by
    rw [axis_reflect]
    exact ⟨hl, by linarith⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hxy ((continuousOn_axis hb).mono hs) hz
  exact ⟨t, hs ht, he⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate
