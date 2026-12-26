module

public import ONModel3D.StatisticalMechanics.Cylinder.Zoom.Coefficient
import Mathlib.Tactic

/-! A uniform pointwise error on a compact ball costs its volume times that error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Zoom

open MeasureTheory Set Filter Rotor Chart Direction
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+} {β ρ C b ε : ℝ} {r : ℕ}

/-- Volume of the transverse closed ball in the product norm. -/
def capacity (N : ℕ+) (R : ℝ) : ℝ := volume.real (Metric.closedBall (0 : Field N) R)

theorem capacity_nonneg (N : ℕ+) (R : ℝ) : 0 ≤ capacity N R := measureReal_nonneg

theorem compact_bound {F : Spin N → ℂ} (hf : ∀ s, ‖F s‖ ≤ C) (L : ℕ+) (R : ℝ) :
    ‖∫ a in Metric.closedBall 0 R, F (point L a)‖ ≤ C * capacity N R :=
  norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun _ _ => hf _

theorem compact_error {δ R : ℝ} {F : Spin N → ℂ} {G : Field N → ℂ}
    (hm : StronglyMeasurable F) (hg : StronglyMeasurable G)
    (hf : ∀ s, ‖F s‖ ≤ C)
    (ha : ∀ a, ‖a‖ ≤ R → ‖F (point L a) - (profile ρ r a : ℂ) * G a‖ ≤ δ) :
    ‖(∫ a in Metric.closedBall 0 R, F (point L a)) -
      ∫ a in Metric.closedBall 0 R, profile ρ r a • G a‖ ≤ δ * capacity N R := by
  let A := Metric.closedBall (0 : Field N) R
  have hi : Integrable (fun a => F (point L a)) (volume.restrict A) :=
    Integrable.mono' (integrableOn_const (C := C) measure_closedBall_lt_top.ne)
      (hm.comp_measurable (continuous_point N L).measurable).aestronglyMeasurable
      (ae_of_all _ fun _ => hf _)
  have hu (x : Field N) (hx : x ∈ A) : ‖F (point L x) - profile ρ r x • G x‖ ≤ δ := by
    rw [Complex.real_smul]
    exact ha x (by simpa [A, Metric.mem_closedBall] using hx)
  have hj : Integrable (fun x => profile ρ r x • G x) (volume.restrict A) := by
    refine Integrable.mono' (integrableOn_const (C := C + δ) measure_closedBall_lt_top.ne)
      (((continuous_profile N ρ r).stronglyMeasurable.smul hg).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    have h := norm_sub_le (F (point L x)) (F (point L x) - profile ρ r x • G x)
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add (hf _) (hu x hx))
  rw [← integral_sub hi hj]
  exact norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top hu

theorem exists_tolerance (N : ℕ+) (R : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ * capacity N R < ε := by
  have hv := capacity_nonneg N R
  refine ⟨ε / (capacity N R + 1), by positivity, ?_⟩
  calc
    _ < ε / (capacity N R + 1) * (capacity N R + 1) :=
      mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
    _ = _ := div_mul_cancel₀ _ (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Zoom
end
