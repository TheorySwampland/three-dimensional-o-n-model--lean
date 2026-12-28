module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Smoothing.Convolution

/-! Uniform domination by one fixed nonnegative test. The same majorant
controls point measurements on cells, their smoothed versions and their
differences divided by the seventh power of the smoothing length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Smoothing

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Metric


local instance : IsFiniteMeasure (volume.restrict Cell.cube) :=
  isFiniteMeasure_restrict.mpr Cell.compact_cube.measure_lt_top.ne

theorem test_compact {f : RealTest} (hf : HasCompactSupport ⇑f) (h : ℝ) :
    HasCompactSupport ⇑(test f hf h) := convolve_compact hf h

/-- Apply the magnetic smoothing before taking the mean on each lattice cell. -/
def sampled (b : Spacing) (f : RealTest) (hf : HasCompactSupport ⇑f) (h : ℝ) : RealTest :=
  Cell.probe (test f hf h) (test_compact hf h) b.val

theorem sampled_compact (b : Spacing) (f : RealTest) (hf : HasCompactSupport ⇑f) (h : ℝ) :
    HasCompactSupport ⇑(sampled b f hf h) :=
  Cell.average_compact (test_compact hf h) _

theorem sampled_zero (b : Spacing) (f : RealTest) (hf : HasCompactSupport ⇑f) :
    sampled b f hf 0 = Cell.probe f hf b.val := by
  have he : test f hf 0 = f := SchwartzMap.ext (convolve_zero f)
  apply SchwartzMap.ext
  intro x
  simp only [sampled, Cell.probe_apply, he]

theorem sampled_error (b : Spacing) (f : RealTest) (hf : HasCompactSupport ⇑f)
    (h : ℝ) (x : Point 2) :
    |sampled b f hf h x - sampled b f hf 0 x| ≤
      SchwartzMap.seminorm ℝ 0 7 f * |h| ^ 7 := by
  have hi (g : RealTest) : IntegrableOn (fun y => g (x + b.val • y)) Cell.cube :=
    ContinuousOn.integrableOn_compact Cell.compact_cube
      (g.continuous.comp (show Continuous (fun y => x + b.val • y) by fun_prop)).continuousOn
  rw [sampled_zero]
  simp only [sampled, Cell.probe_apply, Cell.average]
  rw [← integral_sub (hi _) (hi _), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const
    (C := SchwartzMap.seminorm ℝ 0 7 f * |h| ^ 7) (ae_of_all _ fun y => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]
    exact convolution_error f h _
  · simp [Cell.cube_mass]

theorem sampled_bound (b : Spacing) (f : RealTest) (hf : HasCompactSupport ⇑f) (x : Point 2) :
    |sampled b f hf 0 x| ≤ SchwartzMap.seminorm ℝ 0 0 f := by
  rw [sampled_zero, Cell.probe_apply, Cell.average, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const
    (C := SchwartzMap.seminorm ℝ 0 0 f) (ae_of_all _ fun y => ?_)).trans_eq ?_
  · simpa only [pow_zero, one_mul] using
      SchwartzMap.norm_pow_mul_le_seminorm ℝ f 0 (x + b.val • y)
  · simp [Cell.cube_mass]

theorem sampled_support (b : Spacing) (f : RealTest) (hf : HasCompactSupport ⇑f)
    (hb : b.val ≤ 1) {h : ℝ} (hh : |h| ≤ 1) :
    tsupport ⇑(sampled b f hf h) ⊆ cthickening 1 (cthickening 7 (tsupport ⇑f)) := by
  have hi : tsupport ⇑(test f hf h) ⊆ cthickening 7 (tsupport ⇑f) :=
    (convolve_support f h).trans (cthickening_mono
      (mul_le_of_le_one_right (by norm_num) hh) _)
  exact (Cell.average_support (test f hf h) b.val).trans
    ((cthickening_mono (by rwa [abs_of_pos b.property]) _).trans
      (cthickening_subset_of_subset _ hi))

theorem sampled_majorant (f : RealTest) (hf : HasCompactSupport ⇑f) :
    ∃ g : RealTest, HasCompactSupport ⇑g ∧ ∀ b : Spacing, b.val ≤ 1 → ∀ h : ℝ, |h| ≤ 1 →
      ∀ x : Point 2, |sampled b f hf h x| ≤ g x ∧
        |sampled b f hf h x - sampled b f hf 0 x| ≤ |h| ^ 7 * g x := by
  let L := cthickening 1 (cthickening 7 (tsupport ⇑f))
  have hc : IsCompact L := hf.isCompact.cthickening.cthickening
  obtain ⟨R, hR, hL⟩ := hc.isBounded.exists_pos_norm_le
  let φ : ContDiffBump (0 : Point 2) := ⟨R, R+1, hR, lt_add_one R⟩
  let A := SchwartzMap.seminorm ℝ 0 0 f
  let C := SchwartzMap.seminorm ℝ 0 7 f
  have ha : 0 ≤ A := apply_nonneg _ _
  have hC : 0 ≤ C := apply_nonneg _ _
  let H (x : Point 2) := (A+C) * φ x
  have hs : ContDiff ℝ ∞ H := contDiff_const.mul φ.contDiff
  have hk : HasCompactSupport H := φ.hasCompactSupport.mul_left
  refine ⟨hk.toSchwartzMap hs, hk, fun b hb h hh x => ?_⟩
  change |sampled b f hf h x| ≤ H x ∧
    |sampled b f hf h x - sampled b f hf 0 x| ≤ |h| ^ 7 * H x
  by_cases hx : x ∈ L
  · have he : H x = A + C := by
      unfold H
      rw [φ.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hL x hx), mul_one]
    rw [he]
    have ht := sampled_error b f hf h x
    refine ⟨?_, ht.trans ?_⟩
    · have hu := (abs_sub_abs_le_abs_sub _ _).trans
        (ht.trans (mul_le_of_le_one_right hC (pow_le_one₀ (abs_nonneg h) hh)))
      exact (sub_le_iff_le_add'.mp hu).trans (add_le_add (sampled_bound b f hf x) le_rfl)
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) (by positivity)
  · have hz (r : ℝ) (hr : |r| ≤ 1) : sampled b f hf r x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hh' => hx (sampled_support b f hf hb hr hh'))
    have hn : 0 ≤ H x := mul_nonneg (add_nonneg ha hC) φ.nonneg
    rw [hz h hh, hz 0 (by norm_num), sub_self, abs_zero]
    exact ⟨hn, mul_nonneg (by positivity) hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Smoothing
end
