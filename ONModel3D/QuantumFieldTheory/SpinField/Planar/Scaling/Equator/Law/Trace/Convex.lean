module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace.Spectrum
public import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A positive smoothing of the trace window suffices. On the whole
line its bounded convex average is constant. The fixed endpoint makes
that constant zero, so some translate of the original window vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace

open Filter MeasureTheory Set
open scoped Topology

def average (κ : Measure ℝ) (F : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t, F (s + t) ∂κ

private theorem convex_le {G : ℝ → ℝ} {B : ℝ}
    (hc : ConvexOn ℝ univ G) (hb : ∀ x, G x ≤ B) (x y : ℝ) : G y ≤ G x := by
  have ht : Tendsto (fun u : ℝ => (1 - u) * G x + u * B) (𝓝[>] 0) (𝓝 (G x)) := by
    have h : Continuous (fun u : ℝ => (1 - u) * G x + u * B) := by fun_prop
    simpa using h.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with u hu hu'
  have hp : 0 < u := hu
  let z := (y - (1 - u) * x) / u
  have h := hc.2 (mem_univ x) (mem_univ z) (sub_nonneg.mpr (le_of_lt hu')) hp.le
    (sub_add_cancel 1 u)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, show u * z = y - (1-u)*x from
    mul_div_cancel₀ _ hp.ne', add_comm _ (y - _), sub_add_cancel] at h
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hb z) hp.le) _)

/-- The averaging measure may have gaps or atoms. Only positivity and
nonzero finite mass enter the argument. -/
theorem exists_zero {κ : Measure ℝ} [IsFiniteMeasure κ] [NeZero κ]
    {F : ℝ → ℝ} {C : ℝ} (hm : Measurable F) (hn : 0 ≤ F) (hb : ∀ t, F t ≤ C)
    (hc : ConvexOn ℝ univ (average κ F)) {s : ℕ → ℝ}
    (hl : ∀ t, Tendsto (fun j => F (s j + t)) atTop (𝓝 0)) : ∃ t, F t = 0 := by
  have hmeas (u : ℝ) : AEStronglyMeasurable (fun t => F (u + t)) κ :=
    (hm.comp (measurable_const.add measurable_id)).aestronglyMeasurable
  have hbound (u t : ℝ) : ‖F (u + t)‖ ≤ C := by
    rw [Real.norm_of_nonneg (hn _)]
    exact hb _
  have hi (u : ℝ) : Integrable (fun t => F (u + t)) κ :=
    (integrable_const C).mono' (hmeas u) (Eventually.of_forall (hbound u))
  have hmax (u : ℝ) : average κ F u ≤ ∫ _ : ℝ, C ∂κ :=
    integral_mono (hi u) (integrable_const _) fun t => hb _
  have ht : Tendsto (fun j => average κ F (s j)) atTop (𝓝 0) := by
    simpa only [integral_zero, average] using tendsto_integral_of_dominated_convergence
      (F := fun j t => F (s j + t)) (f := fun _ => 0) (fun _ => C)
      (fun j => hmeas _) (integrable_const C)
      (fun j => Eventually.of_forall (hbound _)) (Eventually.of_forall hl)
  have hz : average κ F 0 = 0 :=
    le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun j => convex_le hc hmax _ 0))
      (integral_nonneg fun t => hn (0+t))
  have h := (integral_eq_zero_iff_of_nonneg (fun t => hn (0+t)) (hi 0)).mp hz
  obtain ⟨t, ht'⟩ := h.exists
  exact ⟨0 + t, ht'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace
end
