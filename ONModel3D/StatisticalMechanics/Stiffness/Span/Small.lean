module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Reading
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Row
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Stretch
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two estimates for the mean of small random quantities. A bounded quantity
which is small after multiplication with a height is small in the mean, if the
height has a power tail at zero. The covariances of a sign with distant signs
have a stretched exponential sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open MeasureTheory
open Color (amplitude covariance height shade)
open Mark (Axes)
open Retain (stretch stretch_pos stretch_half stretch_anti)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

/-- A bounded quantity Q with a small product Q X. -/
theorem lintegral_ratio_le {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {X d Q : A → ℝ} (hX : Measurable X) (hd0 : ∀ ω, 0 ≤ d ω)
    (hdi : Integrable d μ) {B C K c s : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hc1 : c < 1) (hs : 0 < s) (hs1 : s ≤ 1) (hK' : ∫ ω, d ω ∂μ ≤ K * s)
    (hQ : ∀ᵐ ω ∂μ, Q ω ≤ B ∧ Q ω * X ω ≤ d ω)
    (h : ∀ t : ℝ, 0 < t → μ.real {ω | X ω < t} ≤ C * t ^ c) :
    ∫⁻ ω, ENNReal.ofReal (Q ω) ∂μ ≤ ENNReal.ofReal ((B * C + K) * s ^ (c / 2)) := by
  let t := s ^ (1 / 2 : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos hs _
  have hm : MeasurableSet {ω | X ω < t} := measurableSet_lt hX measurable_const
  have h1 : ∀ᵐ ω ∂μ, ENNReal.ofReal (Q ω) ≤
      {ω | X ω < t}.indicator (fun _ => ENNReal.ofReal B) ω + ENNReal.ofReal (d ω / t) := by
    filter_upwards [hQ] with ω hω
    by_cases hx : X ω < t
    · rw [Set.indicator_of_mem (s := {ω | X ω < t}) hx]
      exact (ENNReal.ofReal_le_ofReal hω.1).trans le_self_add
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
      rw [le_div_iff₀ ht]
      rcases le_total 0 (Q ω) with hq | hq
      · exact (mul_le_mul_of_nonneg_left (not_lt.mp hx) hq).trans hω.2
      · exact (mul_nonpos_of_nonpos_of_nonneg hq ht.le).trans (hd0 ω)
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_add_left (measurable_const.indicator hm), lintegral_indicator_const hm,
    ← ofReal_integral_eq_lintegral_ofReal (hdi.div_const t)
      (ae_of_all _ fun ω => div_nonneg (hd0 ω) ht.le), integral_div, ← ofReal_measureReal,
    ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_add (mul_nonneg hB measureReal_nonneg)
      (div_nonneg (integral_nonneg hd0) ht.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : t ^ c = s ^ (c / 2) := by
    rw [← Real.rpow_mul hs.le]
    exact congrArg _ (by ring)
  have h3 : B * μ.real {ω | X ω < t} ≤ B * C * s ^ (c / 2) := by
    rw [mul_assoc, ← h2]
    exact mul_le_mul_of_nonneg_left (h t ht) hB
  have h4 : (∫ ω, d ω ∂μ) / t ≤ K * s ^ (c / 2) := by
    rw [div_le_iff₀ ht, mul_assoc, ← Real.rpow_add hs]
    refine hK'.trans (mul_le_mul_of_nonneg_left ?_ hK)
    conv_lhs => rw [← Real.rpow_one s]
    exact Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith only [hc1])
  rw [add_mul]
  exact add_le_add h3 h4

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem covariance_eq (β : ℝ) (a : Site → ℝ) (x z : Site) :
    covariance β 0 a x z = Frozen.signCovariance β 0 a x z := rfl

theorem covariance_nonneg (hβ : 0 ≤ β) (v : SpinSpace N) (η : SpinConfiguration N) (x z : Site) :
    0 ≤ covariance β 0 (amplitude v η) x z :=
  Color.covariance_nonneg hβ le_rfl (Local.amplitude_nonneg v η) x z

theorem measurable_covariance (hβ : 0 ≤ β) (v : SpinSpace N) (x z : Site) :
    Measurable fun η : SpinConfiguration N => covariance β 0 (amplitude v η) x z :=
  Local.measurable_signCovariance hβ 0 v x z

theorem integrable_covariance (hβ : 0 ≤ β) (v : SpinSpace N) (x z : Site) :
    Integrable (fun η => covariance β 0 (amplitude v η) x z) (shade E ν).toMeasure := by
  refine Integrable.of_bound (measurable_covariance hβ v x z).aestronglyMeasurable 1
    (ae_of_all _ fun η => ?_)
  rw [Real.norm_of_nonneg (covariance_nonneg hβ v η x z)]
  exact Color.covariance_le_one hβ le_rfl (Local.amplitude_nonneg v η) x z

/-- The covariances of the sign at a site with a set of distant signs. -/
theorem HasDecay.sum_le (hβ : 0 ≤ β) {v : SpinSpace N} (h : HasDecay β E ν v) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (z : Site) (l : ℝ) (D : Finset Site), 0 ≤ l →
      (∀ w ∈ D, l ≤ dist z w) →
        ∫ η, ∑ w ∈ D, covariance β 0 (amplitude v η) z w ∂(shade E ν).toMeasure ≤
          C * stretch c l := by
  obtain ⟨C, c, hc, h0⟩ := h
  have hC : 0 ≤ C := by
    have h1 := (integral_nonneg fun η => covariance_nonneg hβ v η 0 0).trans (h0 0 0)
    exact nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)
  have hs := Frozen.summable_stretched (half_pos hc)
  refine ⟨C * ∑' w, Frozen.stretched (c / 2) w, c / 2,
    mul_nonneg hC (tsum_nonneg (Frozen.stretched_nonneg _)), half_pos hc, fun z l D hl hD => ?_⟩
  rw [integral_finsetSum _ fun w _ => integrable_covariance hβ v z w]
  have h1 (w) (hw : w ∈ D) : ∫ η, covariance β 0 (amplitude v η) z w ∂(shade E ν).toMeasure ≤
      C * stretch (c / 2) l * Frozen.stretched (c / 2) (w - z) := by
    refine (h0 z w).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    change stretch c (dist z w) ≤ _
    rw [Frozen.stretched_dist, stretch_half]
    exact mul_le_mul_of_nonneg_right (stretch_anti (half_pos hc).le hl (hD w hw))
      (stretch_pos _ _).le
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, mul_right_comm]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) (stretch_pos _ _).le
  have h2 : Summable fun w => Frozen.stretched (c / 2) (w - z) :=
    (Equiv.subRight z).summable_iff.mpr hs
  refine (h2.sum_le_tsum D fun w _ => Frozen.stretched_nonneg _ _).trans_eq ?_
  exact (Equiv.subRight z).tsum_eq (Frozen.stretched (c / 2))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
