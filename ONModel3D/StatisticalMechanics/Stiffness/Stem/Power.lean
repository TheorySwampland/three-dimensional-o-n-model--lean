module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Transfer
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Phase
import ONModel3D.StatisticalMechanics.Stiffness.Span.Power
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Price
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tame
import ONModel3D.StatisticalMechanics.Stiffness.Color.Empty
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The conditional means on an axis with a positive mean are positive almost
surely, they have small inverse moments, and their costs are integrable. This
follows from the power tail at zero, continuity/stem.md section 3 and
continuity/road.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory
open Color (amplitude height magnet)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {u : Spin N}

/-- The conditional mean at one site is rarely small. -/
theorem exists_height_tail (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν)
    (hu : 0 < ⟪u.val, magnetization ν⟫_ℝ) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (x : Site) (t : ℝ), 0 < t →
      ν.toMeasure.real {σ | height β 0 (amplitude u.val σ) x < t} ≤ C * t ^ c := by
  obtain ⟨E, hE⟩ := exists_axes hN (norm_eq_of_mem_sphere u)
  have hc (σ : SpinConfiguration N) : amplitude u.val (Color.cover E σ) = amplitude u.val σ := by
    rw [← hE]
    exact Color.amplitude_p_cover E σ
  obtain ⟨C, c, hc0, -, h⟩ := Retain.phase_power hβ hν hu hc
  refine ⟨|C|, c, abs_nonneg C, hc0, fun x t ht => ?_⟩
  have h1 := h x t ht
  rw [Retain.shade_real (measurableSet_lt (Color.measurable_height hβ.le 0 u x) measurable_const)
    fun σ => by simp only [Set.mem_ofPred_eq, hc]] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg ht.le c))

theorem ae_height_pos (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν)
    (hu : 0 < ⟪u.val, magnetization ν⟫_ℝ) :
    ∀ᵐ σ ∂ν.toMeasure, ∀ x, 0 < height β 0 (amplitude u.val σ) x := by
  obtain ⟨C, c, -, hc, h⟩ := exists_height_tail hN hβ hν hu
  refine ae_all_iff.mpr fun x => ?_
  have h1 : Tendsto (fun t : ℝ => C * t ^ c) (𝓝[>] 0) (𝓝 0) := by
    have h2 := ((Real.continuousAt_rpow_const 0 c (.inr hc.le)).tendsto.const_mul C).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [Real.zero_rpow hc.ne', mul_zero] at h2
  have h3 : ν.toMeasure.real {σ | ¬ 0 < height β 0 (amplitude u.val σ) x} ≤ 0 := by
    refine ge_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (measureReal_mono fun σ hσ => (not_lt.mp hσ).trans_lt ht).trans (h x t ht)
  exact (measureReal_eq_zero_iff).mp (le_antisymm h3 measureReal_nonneg)

/-- One axis with all almost sure properties. -/
theorem ae_regular (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν)
    (hu : 0 < ⟪u.val, magnetization ν⟫_ℝ) : ∀ᵐ σ ∂ν.toMeasure,
      IsInner (amplitude u.val σ) ∧ ∀ x, 0 < magnet β 0 (amplitude u.val σ) x := by
  filter_upwards [ae_inner hβ.le hν.gibbs (norm_eq_of_mem_sphere u), ae_height_pos hN hβ hν hu]
    with σ h1 h2
  exact ⟨h1, fun x => (pos_iff_pos_of_mul_pos (h2 x)).mp (h1 x).1⟩

/-- Small inverse moments of the conditional means, uniform in the site. -/
theorem exists_height_moment (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν)
    (hu : 0 < ⟪u.val, magnetization ν⟫_ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 < q → q < c →
      ∃ C : ℝ, ∀ x, Integrable (fun σ => height β 0 (amplitude u.val σ) x ^ (-q)) ν.toMeasure ∧
        ∫ σ, height β 0 (amplitude u.val σ) x ^ (-q) ∂ν.toMeasure ≤ C := by
  obtain ⟨C, c, hC, hc, h⟩ := exists_height_tail hN hβ hν hu
  refine ⟨c, hc, fun q hq hqc => ⟨q * (2 ^ q / q + C * (2 ^ (q - c) / (c - q))), fun x => ?_⟩⟩
  have h0 (σ : SpinConfiguration N) : 0 ≤ height β 0 (amplitude u.val σ) x :=
    Color.height_nonneg hβ.le le_rfl (Color.amplitude_nonneg _ σ) x
  have hm := Color.measurable_height (N := N) hβ.le 0 u x
  have h1 := Span.lintegral_rpow_le_of_tail (μ := ν.toMeasure)
    (f := fun σ => (height β 0 (amplitude u.val σ) x)⁻¹) (fun σ => inv_nonneg.mpr (h0 σ)) hm.inv hC
      hq hqc fun s hs => by
        have hs0 : 0 < s := two_pos.trans_le hs
        have hsub : {σ | s < (height β 0 (amplitude u.val σ) x)⁻¹} ⊆
            {σ | height β 0 (amplitude u.val σ) x < s⁻¹} := fun σ hσ =>
          (lt_inv_comm₀ hs0 (inv_pos.mp (hs0.trans hσ))).mp hσ
        refine (measureReal_mono hsub).trans ((h x s⁻¹ (inv_pos.mpr hs0)).trans_eq ?_)
        rw [Real.inv_rpow hs0.le, Real.rpow_neg hs0.le]
  have he (σ : SpinConfiguration N) : (height β 0 (amplitude u.val σ) x)⁻¹ ^ q =
      height β 0 (amplitude u.val σ) x ^ (-q) := by
    rw [Real.inv_rpow (h0 σ), Real.rpow_neg (h0 σ)]
  simp only [he] at h1
  have hp : 0 ≤ q * (2 ^ q / q + C * (2 ^ (q - c) / (c - q))) := by
    have := sub_pos.mpr hqc
    positivity
  have hn : 0 ≤ᵐ[ν.toMeasure] fun σ => height β 0 (amplitude u.val σ) x ^ (-q) :=
    ae_of_all _ fun σ => Real.rpow_nonneg (h0 σ) _
  have hms : AEStronglyMeasurable (fun σ => height β 0 (amplitude u.val σ) x ^ (-q)) ν.toMeasure :=
    (hm.pow_const (-q)).aestronglyMeasurable
  refine ⟨⟨hms, (hasFiniteIntegral_iff_ofReal hn).mpr (h1.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hms]
  exact ENNReal.toReal_le_of_le_ofReal hp h1

/-- The costs of the conditional means are integrable. -/
theorem integrable_depth (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν)
    (hu : 0 < ⟪u.val, magnetization ν⟫_ℝ) (x : Site) :
    Integrable (fun σ => depth β (amplitude u.val σ) x) ν.toMeasure := by
  obtain ⟨c, hc, h⟩ := exists_height_moment hN hβ hν hu
  obtain ⟨C, hC⟩ := h (c / 2) (half_pos hc) (half_lt_self hc)
  refine ((hC x).1.const_mul (2 / c)).mono'
    (Color.measurable_height hβ.le 0 u x).log.neg.aestronglyMeasurable ?_
  filter_upwards [ae_regular hN hβ hν hu, ae_height_pos hN hβ hν hu] with σ h1 h2
  rw [Real.norm_of_nonneg (depth_nonneg hβ.le h1.1 x)]
  have h3 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (h2 x) (-(c / 2)))
  rw [Real.log_rpow (h2 x)] at h3
  change -Real.log _ ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith only [h3]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
