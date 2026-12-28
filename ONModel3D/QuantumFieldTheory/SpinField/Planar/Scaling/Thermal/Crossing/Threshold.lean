module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! A small-radius power bound for the diagonal spectral integral
excludes spectral mass below that exponent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open MeasureTheory Filter Real
open scoped Topology ENNReal

/-- Markov's inequality at `r^q` tests the whole strict sublevel `E < q`.
Finiteness there follows from the integral, even when the undamped
spectral measure is infinite. -/
private theorem below_bound {μ : Measure (ℝ × ℕ)} {p C r : ℝ} (hr : 0 < r)
    (hr' : r ≤ 1) (hi : Integrable (fun x => r ^ x.1) μ)
    (hb : (∫ x, r ^ x.1 ∂μ) ≤ C * r ^ p) (q : ℝ) :
    μ {x | x.1 < q} ≠ ∞ ∧ μ.real {x | x.1 < q} ≤ C * r ^ (p - q) := by
  have hq := rpow_pos_of_pos hr q
  have hsub : {x : ℝ × ℕ | x.1 < q} ⊆ {x : ℝ × ℕ | r ^ q ≤ r ^ x.1} :=
    fun _ hx => rpow_le_rpow_of_exponent_ge hr hr' (le_of_lt hx)
  have hfin := hi.measure_ge_lt_top hq
  refine ⟨((measure_mono hsub).trans_lt hfin).ne, ?_⟩
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x : ℝ × ℕ => (rpow_pos_of_pos hr x.1).le) hi (r ^ q)
  rw [rpow_sub hr, ← mul_div_assoc, le_div_iff₀' hq]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin.ne) hq.le).trans
    (hmark.trans hb)

/-- A bound at all sufficiently small radii detects even a non-atomic
spectral floor. No assertion about an atom at the floor is needed. -/
theorem threshold_of_power {μ : Measure (ℝ × ℕ)} {p C : ℝ}
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable (fun x => r ^ x.1) μ ∧
      (∫ x, r ^ x.1 ∂μ) ≤ C * r ^ p) :
    ∀ᵐ x ∂μ, p ≤ x.1 := by
  have hq (q : ℚ) : ∀ᵐ x ∂μ, (q : ℝ) < p → (q : ℝ) ≤ x.1 := by
    by_cases hlt : (q : ℝ) < p
    · have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ {x | x.1 < (q : ℝ)} ≠ ∞ ∧
          μ.real {x | x.1 < (q : ℝ)} ≤ C * r ^ (p - (q : ℝ)) := by
        filter_upwards [h, self_mem_nhdsWithin,
          eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with r hr hp hu
        exact below_bound hp hu.le hr.1 hr.2 q
      have ht : Tendsto (fun r : ℝ => C * r ^ (p - (q : ℝ))) (𝓝[>] 0) (𝓝 0) := by
        have ht' : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa only [mul_zero] using
          (ht'.rpow_const_nhds_zero (sub_pos.mpr hlt)).const_mul C
      have hz := le_antisymm (ge_of_tendsto ht (he.mono fun _ => And.right)) measureReal_nonneg
      have hfin := he.exists.choose_spec.1
      simpa only [ae_iff, hlt, true_implies, not_le] using (measureReal_eq_zero_iff hfin).mp hz
    · exact Eventually.of_forall fun _ hq' => (hlt hq').elim
  filter_upwards [ae_all_iff.mpr hq] with x hx
  by_contra! he
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn he
  exact h₁.not_ge (hx q h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
