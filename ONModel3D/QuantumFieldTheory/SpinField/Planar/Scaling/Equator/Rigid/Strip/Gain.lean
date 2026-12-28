module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Edge
public import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! The upper-edge variations are weighted polynomial moments.
Continuity in the angle needs no regularization at the moving pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open MeasureTheory Filter Set
open scoped Polynomial Topology

variable {P g : ℝ → ℝ}

def gain (P : ℝ → ℝ) (s : ℝ) (q : ℝ[X]) (c : ℝ) :=
  ∫ r in Ioo (0 : ℝ) 1, q.eval r * signal P s c r

private theorem common_bound (h : Band P) (s : ℝ) (hg : Continuous g) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioo 0 1) ∧
      ∀ c r, ‖g r * signal P s c r‖ ≤ B r := by
  obtain ⟨M, _, hM⟩ := h.bound
  refine ⟨fun r => ‖g r * height r‖ * (M + M), ?_, fun c r => ?_⟩
  · exact (((hg.mul continuous_height).norm.mul continuous_const).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  rw [signal, ← mul_assoc, norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (hM _) (hM _))) (norm_nonneg _)

theorem Band.signal_integrable (h : Band P) (s c : ℝ) (hg : Continuous g) :
    IntegrableOn (fun r => g r * signal P s c r) (Ioo 0 1) := by
  obtain ⟨_, hb, hB⟩ := common_bound h s hg
  exact hb.mono' (hg.measurable.mul (h.measurable_signal s c)).aestronglyMeasurable
    (ae_of_all _ (hB c))

theorem Band.continuous_gain (h : Band P) (s : ℝ) (q : ℝ[X]) : Continuous (gain P s q) := by
  obtain ⟨_, hb, hB⟩ := common_bound h s q.continuous
  apply continuous_iff_continuousAt.mpr
  intro c
  apply continuousAt_of_dominated (F := fun a r => q.eval r * signal P s a r) _ _ hb
  · filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume c)] with r hr
    exact continuousAt_const.mul (h.signal_angle s hr.symm)
  · exact Eventually.of_forall fun a => (h.signal_integrable s a q.continuous).aestronglyMeasurable
  exact Eventually.of_forall fun a => ae_of_all _ (hB a)

/-- Vanishing of the polynomial moments implies vanishing against all
continuous tests on the compact edge. -/
theorem Band.test_zero (h : Band P) (s c : ℝ) (hz : ∀ q, gain P s q c = 0)
    (hg : Continuous g) : (∫ r in Ioo (0 : ℝ) 1, g r * signal P s c r) = 0 := by
  have hi : IntegrableOn (signal P s c) (Ioo 0 1) := by
    simpa using h.signal_integrable s c (continuous_const (y := (1 : ℝ)))
  let B := ∫ r in Ioo (0 : ℝ) 1, ‖signal P s c r‖
  have hB : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  rw [← norm_eq_zero]
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  let δ := ε / (B + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg.continuousOn δ hd
  have hh := hz q
  unfold gain at hh
  have he : ‖∫ r in Ioo (0 : ℝ) 1, g r * signal P s c r‖ =
      ‖(∫ r in Ioo (0 : ℝ) 1, q.eval r * signal P s c r) -
        ∫ r in Ioo (0 : ℝ) 1, g r * signal P s c r‖ := by rw [hh, zero_sub, norm_neg]
  rw [he, ← integral_sub (h.signal_integrable s c q.continuous) (h.signal_integrable s c hg)]
  refine (norm_integral_le_of_norm_le (hi.norm.const_mul δ) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [← sub_mul, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hq r (Ioo_subset_Icc_self hr)).le (norm_nonneg _)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
    (div_mul_cancel₀ ε (by positivity : B + 1 ≠ 0))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
