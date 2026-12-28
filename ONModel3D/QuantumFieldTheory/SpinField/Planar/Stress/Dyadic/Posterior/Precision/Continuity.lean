module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Derivative

/-! Continuity of the posterior moments through zero precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision


variable {Ω K U : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [Fintype K] [TopologicalSpace U] [FirstCountableTopology U]
    {S : U → K → Ω → ℝ} {X Y : Ω → ℝ}

theorem continuous_mean (μ : ProbabilityMeasure Ω)
    (hs : ∀ t i, Continuous (S t i)) (ht : ∀ i ω, Continuous fun t => S t i ω)
    (hX : Continuous X) (p : Sample Ω K) :
    Continuous fun t => mean μ (S t) X p := by
  have ha (t) := measurable_signal (fun i => (hs t i).measurable)
  have hb (x : Ω) : Continuous fun t => signal (S t) x :=
    continuous_pi fun i => ht i x
  have hz : Continuous fun t => report (S t) p := by
    simp only [report, Heat.read, one_smul]
    exact (hb p.1).add continuous_const
  exact Heat.continuous_post_mean ha hb hz one_pos
    (hX.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem continuous_cov (μ : ProbabilityMeasure Ω)
    (hs : ∀ t i, Continuous (S t i)) (ht : ∀ i ω, Continuous fun t => S t i ω)
    (hX : Continuous X) (hY : Continuous Y) (p : Sample Ω K) :
    Continuous fun t => cov μ (S t) X Y p :=
  (continuous_mean μ hs ht (hX.mul hY) p).sub
    ((continuous_mean μ hs ht hX p).mul (continuous_mean μ hs ht hY p))

theorem continuous_risk (μ : ProbabilityMeasure Ω)
    (hs : ∀ t i, Continuous (S t i)) (ht : ∀ i ω, Continuous fun t => S t i ω)
    (hX : Continuous X) : Continuous fun t => risk μ (S t) X := by
  obtain ⟨D, hd⟩ := compact_bound hX
  have hm (t) := fun i => (hs t i).measurable
  refine continuous_of_dominated (bound := fun _ => 2 * (D * D))
    (fun t => (measurable_cov μ (hm t) hX.measurable hX.measurable).aestronglyMeasurable)
    (fun t => .of_forall fun p => ?_) (integrable_const _)
    (.of_forall fun p => continuous_cov μ hs ht hX hX p)
  have hp := post_probability μ (hm t) (report (S t) p)
  exact (Real.norm_eq_abs _).trans_le (abs_covariance (post μ (S t) (report (S t) p)) hd hd)

theorem continuous_cross (μ : ProbabilityMeasure Ω)
    (hs : ∀ t i, Continuous (S t i)) (ht : ∀ i ω, Continuous fun t => S t i ω)
    (hX : Continuous X) (hY : Continuous Y) :
    Continuous fun t => cross μ (S t) X Y := by
  obtain ⟨D, hd⟩ := compact_bound hX
  obtain ⟨B, hb⟩ := compact_bound hY
  have hm (t) := fun i => (hs t i).measurable
  refine continuous_of_dominated (bound := fun _ => (2 * (D * B)) ^ 2)
    (fun t => ((measurable_cov μ (hm t) hX.measurable hY.measurable).pow_const 2).aestronglyMeasurable)
    (fun t => .of_forall fun p => ?_) (integrable_const _)
    (.of_forall fun p => (continuous_cov μ hs ht hX hY p).pow 2)
  have hp := post_probability μ (hm t) (report (S t) p)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_covariance (post μ (S t) (report (S t) p)) hd hb) _

variable {I J : Type} [Fintype I] [Fintype J]
    {A : I → Ω → ℝ} {B : J → Ω → ℝ} {a b : U → ℝ}

omit [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [Fintype I] [Fintype J] [FirstCountableTopology U] in
theorem continuous_two_at (A : I → Ω → ℝ) (B : J → Ω → ℝ)
    (ha : Continuous a) (hb : Continuous b) (u : I ⊕ J) (ω : Ω) :
    Continuous fun t => two A B (a t) (b t) u ω := by
  cases u with
  | inl i => exact ha.sqrt.mul continuous_const
  | inr j => exact hb.sqrt.mul continuous_const

theorem continuous_uncertainty (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j))
    (ha : Continuous a) (hb : Continuous b) :
    Continuous fun t => uncertainty μ A B (a t) (b t) :=
  continuous_finsetSum _ fun i _ => continuous_risk μ
    (S := fun t => two A B (a t) (b t)) (fun t => continuous_two hA hB (a t) (b t))
    (continuous_two_at A B ha hb) (hA i)

theorem continuous_total (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j))
    (ha : Continuous a) (hb : Continuous b) :
    Continuous fun t => total μ A B (a t) (b t) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_cross μ (S := fun t => two A B (a t) (b t))
      (fun t => continuous_two hA hB (a t) (b t)) (continuous_two_at A B ha hb) (hA i) (hB j)

theorem continuous_improvement (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j))
    (ha : Continuous a) (hb : Continuous b) :
    Continuous fun t => improvement μ A B (a t) (b t) :=
  (continuous_uncertainty μ hA hB ha (continuous_const (y := 0))).sub
    (continuous_uncertainty μ hA hB ha hb)

theorem continuous_information_left (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) (k : ℝ) :
    Continuous fun h => information μ A B h k := by
  have hl (s : ℝ) : Continuous fun h => energy μ (two A B h s) := by
    have hc : Continuous fun t => energy μ (left A B s t) :=
      continuous_iff_continuousAt.mpr fun t => (energy_left_derivative μ hA hB s t).continuousAt
    exact hc.comp Real.continuous_sqrt
  simp_rw [fun h => information_eq μ hA hB h k]
  exact (((hl k).sub (hl 0)).sub continuous_const).add continuous_const

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
