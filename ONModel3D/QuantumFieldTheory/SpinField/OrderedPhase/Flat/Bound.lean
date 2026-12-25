module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.WindowMass

/-! One convergent variance bounds the whole sequence of profiles in the flat
limits of large-charge/exponent.md. The coarse lower comparison gives a
constant multiple of the unit value on a fixed frequency ball, where the
sampled transforms keep a positive mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat

open Filter MeasureTheory QFTInfra.Foundation Critical Spectral
open scoped Topology

variable {R : ℕ → Scale} {f : RealTest} {V : ℝ}

theorem exists_eventually_windowMass (hR : Tendsto R atTop atTop) (hf : f ≠ 0) :
    ∃ r m : ℝ, 0 < r ∧ 0 < m ∧
      ∀ᶠ k in atTop, m ≤ windowMass r (sampledTransform (spacing (R k)) f) := by
  obtain ⟨r, hr, hm⟩ := exists_windowMass_pos hf
  refine ⟨r, _, hr, half_pos hm, ?_⟩
  by_contra hn
  obtain ⟨φ, hφ, hle⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  have ha : Vanishing fun j => spacing (R (φ j)) := vanishing_spacing (hR.comp hφ.tendsto_atTop)
  have h := windowMass_le_of_tendsto (R := r) (continuous_windowTransform f)
    (fun j => continuous_sampledTransform _ f) (tendsto_sampledTransform ha f) (half_pos hm).le
    tendsto_const_nhds (.of_forall fun j => (not_le.mp (hle j)).le)
  linarith

theorem Shape.one_le {B : ℝ → ℝ} (h : Shape B) {r t : ℝ} (hr : 1 ≤ r) (ht : 0 < t) (htr : t ≤ r) :
    B 1 ≤ r ^ 2 * B t := by
  have h1 := h.le_ratio one_pos hr
  rw [div_one] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (h.decreasing ht (ht.trans_le htr) htr) (sq_nonneg r))

theorem exists_profile_bound {v : ℕ → Point 2 → ℝ} {B : ℕ → ℝ → ℝ}
    (hR : Tendsto R atTop atTop) (hB : ∀ k, Shape (B k)) (hv : ∀ k, 0 ≤ᵐ[volume] v k)
    (hl : ∀ k, ∀ᵐ q ∂(volume : Measure (Point 2)), 0 < ‖q‖ → 3 * ‖q‖ ≤ (R k).val →
      B k (3 * ‖q‖) ≤ 4 * v k q)
    (hf : f ≠ 0)
    (hi : ∀ k, Integrable fun q => v k q * ‖sampledTransform (spacing (R k)) f q‖ ^ 2)
    (hV : Tendsto (fun k => ∫ q, v k q * ‖sampledTransform (spacing (R k)) f q‖ ^ 2)
      atTop (𝓝 V)) :
    ∃ C : ℝ, ∀ᶠ k in atTop, B k 1 ≤ C := by
  obtain ⟨r, m, hr, hm, hmass⟩ := exists_eventually_windowMass hR hf
  let c := (3 * r + 1) ^ 2
  have hgrow : Tendsto (fun k => (R k).val) atTop atTop := tendsto_Ioi_atTop.mp hR
  refine ⟨4 * c * (V + 1) / m, ?_⟩
  filter_upwards [hmass, hgrow.eventually_ge_atTop (3 * r),
    hV.eventually (ge_mem_nhds (lt_add_one V))] with k hk hrk hVk
  have h1 := (hB k).nonneg 1 one_pos
  let g (q : Point 2) := ‖sampledTransform (spacing (R k)) f q‖ ^ 2
  have hg : IntegrableOn g (Metric.closedBall 0 r) :=
    ((continuous_sampledTransform _ f).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  rw [le_div_iff₀ hm]
  calc
    B k 1 * m ≤ B k 1 * windowMass r (sampledTransform (spacing (R k)) f) :=
      mul_le_mul_of_nonneg_left hk h1
    _ = ∫ q in Metric.closedBall (0 : Point 2) r, B k 1 * g q := (integral_const_mul _ _).symm
    _ ≤ ∫ q in Metric.closedBall (0 : Point 2) r, 4 * c * (v k q * g q) := by
      refine setIntegral_mono_ae_restrict (hg.const_mul _) ((hi k).integrableOn.const_mul _) ?_
      filter_upwards [ae_restrict_of_ae (hl k), ae_restrict_of_ae ae_frequency_pos,
        ae_restrict_mem measurableSet_closedBall] with q hq hp hb
      rw [mem_closedBall_zero_iff] at hb
      have h3 := (hB k).one_le (r := 3 * r + 1) (t := 3 * ‖q‖) (by linarith) (by positivity)
        (by linarith)
      have h4 := h3.trans (mul_le_mul_of_nonneg_left (hq hp (by linarith)) (sq_nonneg _))
      refine (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)).trans_eq ?_
      simp only [c, g]
      ring
    _ = 4 * c * ∫ q in Metric.closedBall (0 : Point 2) r, v k q * g q := integral_const_mul _ _
    _ ≤ 4 * c * (V + 1) := by
      refine mul_le_mul_of_nonneg_left ((setIntegral_le_integral (hi k) ?_).trans hVk)
        (by positivity)
      filter_upwards [hv k] with q hq
      exact mul_nonneg hq (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat
end
