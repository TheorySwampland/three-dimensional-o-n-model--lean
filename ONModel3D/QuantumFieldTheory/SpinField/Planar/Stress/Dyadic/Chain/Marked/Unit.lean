module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Dose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Derivative

/-!
# The physical magnetic probe in the units of a mesh sensor

Use a fixed profile supported inside the reference cell. The physical
radius is unchanged. The signed weights of the mollifier are carried
by the profile itself, and the height is nonnegative.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Marked

open Critical NonGaussian Scaling Filter
open Response (mesh mesh_val)
open scoped ContDiff Topology


def radial : Grid.Window where
  value x := Response.Smoothing.kernel ((16 : ℝ) • x)
  smooth := Response.Smoothing.smooth_kernel.comp
    (show ContDiff ℝ ∞ (fun x : Point 2 => (16 : ℝ) • x) by fun_prop)
  support := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    have h := Response.Smoothing.kernel_support
      (subset_tsupport _ (show Response.Smoothing.kernel ((16 : ℝ) • x) ≠ 0 from hx))
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num :
      (0 : ℝ) ≤ 16)] at h
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith

def span (n : ℕ) (h : ℝ) : ℝ := 64 * n * h

def amplitude (z : Spacing → Spacing) (n : ℕ) (h : ℝ) : ℝ :=
  h * (mesh n).val ^ 3 * (z (mesh n)).val

def magneticMass (ν : Grid.Law) (n : ℕ) (h : ℝ) : ℝ :=
  span n h ^ 3 * boxSum ν (2 * ⌊span n h⌋₊)

def height (ν : Grid.Law) (z : Spacing → Spacing) (n : ℕ) (h : ℝ) : ℝ :=
  (amplitude z n h * Real.sqrt (magneticMass ν n h) / Real.sqrt (4 ^ 3)) ^ 2

variable {ν : Grid.Law} {z : Spacing → Spacing} {n : ℕ} {h : ℝ}

theorem span_pos (hn : 0 < n) (hh : 0 < h) : 0 < span n h := by unfold span; positivity

theorem mass_pos (hν : IsFreeBoundaryState betaChi ν) (hn : 0 < n) (hh : 0 < h) :
    0 < magneticMass ν n h :=
  mul_pos (pow_pos (span_pos hn hh) _) (Threshold.boxSum_pos hν _)

theorem height_identity (hν : IsFreeBoundaryState betaChi ν) (hn : 0 < n) (hh : 0 < h) :
    Real.sqrt (height ν z n h) * Real.sqrt (4 ^ 3) * Grid.normalization ν (span n h) =
      amplitude z n h := by
  have hb : 0 < amplitude z n h :=
    mul_pos (mul_pos hh (pow_pos (mesh n).property _)) (z (mesh n)).property

  have hm := Real.sqrt_pos.mpr (mass_pos hν hn hh)
  change _ * _ * (Real.sqrt (magneticMass ν n h))⁻¹ = _
  rw [height, Real.sqrt_sq (by positivity), div_mul_cancel₀ _ (by positivity), mul_assoc,
    mul_inv_cancel₀ hm.ne', mul_one]

private theorem small_box (hn : 0 < n) (hh : 0 < h) (hu : 128 * h ≤ 1) :
    2 * ⌊span n h⌋₊ ≤ n := by
  have hs := Nat.floor_le (span_pos hn hh).le
  have h₁ : 2 * (⌊span n h⌋₊ : ℝ) ≤ (n : ℝ) := by
    unfold span at *
    linarith only [hs, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)]
  exact_mod_cast h₁

theorem height_bound (hν : IsFreeBoundaryState betaChi ν) (hn : 0 < n) (hh : 0 < h)
    (hu : 128 * h ≤ 1) {A : ℝ} (ha : h ^ 2 * A ≤ 1)
    (hb : (z (mesh n)).val ^ 2 * boxSum ν n ≤ A * (n : ℝ) ^ 3) :
    height ν z n h ≤ 2 := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : span n h ≤ (n : ℝ) := by
    unfold span
    linarith only [mul_le_mul_of_nonneg_left hu hp.le, hp]

  have hm := (Threshold.boxSum_mono hν) (small_box hn hh hu)
  have hb' := (mul_le_mul_of_nonneg_left hm (sq_nonneg (z (mesh n)).val)).trans hb
  have hu' := mul_le_mul (pow_le_pow_left₀ (span_pos hn hh).le hs 3) hb'
    (mul_nonneg (sq_nonneg _) (Threshold.boxSum_pos hν _).le) (pow_nonneg hp.le 3)
  rw [height, div_pow, mul_pow, Real.sq_sqrt (mass_pos hν hn hh).le,
    Real.sq_sqrt (by positivity), div_le_iff₀ (by norm_num : (0 : ℝ) < 4 ^ 3)]
  calc
    _ = h ^ 2 * (span n h ^ 3 * ((z (mesh n)).val ^ 2 * boxSum ν (2 * ⌊span n h⌋₊))) /
        (n : ℝ)^6 := by
      rw [amplitude, magneticMass, mesh_val hn]
      field_simp
    _ ≤ h ^ 2 * ((n : ℝ)^3 * (A * (n : ℝ)^3)) / (n : ℝ)^6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu' (sq_nonneg _)) (by positivity)
    _ = h ^ 2 * A := by field_simp
    _ ≤ 2 * 4 ^ 3 := by linarith only [ha]

open QFTInfra.CFT QFTInfra.Field.CorrelationFunction

theorem eventually_height {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Critical.Interaction.Kernel 2} {Δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hs : IsRawField S)
    (hl : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ h, 0 < h → h ≤ ε → height ν z n h ≤ 2 := by
  obtain ⟨A, hA, he⟩ := Gap.Pressure.box_upper hν hs hl
  refine ⟨min (1 / 128) (Real.sqrt A)⁻¹, by positivity, ?_⟩
  filter_upwards [he, eventually_gt_atTop 0] with n hn hn' t ht hu
  refine height_bound hν hn' ht (by linarith only [(le_min_iff.mp hu).1]) ?_ hn
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le (le_min_iff.mp hu).2 2) hA.le).trans_eq ?_
  rw [inv_pow, Real.sq_sqrt hA.le, inv_mul_cancel₀ hA.ne']

end Marked

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
