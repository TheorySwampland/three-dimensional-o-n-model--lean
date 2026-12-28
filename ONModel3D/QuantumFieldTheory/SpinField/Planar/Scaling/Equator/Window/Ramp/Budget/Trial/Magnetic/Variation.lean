module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Evidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Effect of old sign reports on a newly revealed wall

The error is integrated over the wall under its law before the signs
are observed. The bound allows arbitrary tests selected using the signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) (Q : Finset Site)

def deviation : ℝ :=
  ∫ x, |evidence ν X U (J ∪ Q) D A (fill Q (p,x)) - 1| ∂reading ν X U J D ∅ p Q

theorem deviation_nonneg : 0 ≤ deviation ν X U J D A p Q :=
  integral_nonneg fun _ => abs_nonneg _

theorem nextDensity_measurable :
    Measurable (Function.uncurry fun p => nextDensity ν X U J D A p Q) :=
  ((measurable_density ..).comp (measurable_fill Q)).div
    ((measurable_density ..).comp measurable_fst)

variable {U J Q}

theorem measurable_deviation (hq : Q ⊆ U \ J) :
    Measurable fun p => deviation ν X U J D A p Q := by
  simp only [deviation,integral_reading_density ν X D ∅ _ hq]
  exact ((nextDensity_measurable ν X U J D ∅ Q).mul
    (((measurable_evidence ν X U (J ∪ Q) D A).comp (measurable_fill Q)).sub
      (measurable_const (a := (1 : ℝ)))).abs).stronglyMeasurable.integral_prod_right'.measurable

theorem evidence_sub_one_le (hq : Q ⊆ U \ J) :
    |evidence ν X U J D A p - 1| ≤ deviation ν X U J D A p Q := by
  have hi : Integrable (fun x => evidence ν X U (J ∪ Q) D A (fill Q (p,x)))
      (reading ν X U J D ∅ p Q) :=
    (continuous_evidence_next ..).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := abs_integral_le_integral_abs (μ := reading ν X U J D ∅ p Q)
    (f := fun x => evidence ν X U (J ∪ Q) D A (fill Q (p,x)) - 1)
  rw [integral_sub hi (integrable_const _),evidence_average ν X U J D A p hq,
    integral_const,probReal_univ,one_smul] at h
  exact h

theorem variation_eq (hq : Q ⊆ U \ J) :
    evidence ν X U J D A p *
      (∫ x, |nextDensity ν X U J D A p Q x - nextDensity ν X U J D ∅ p Q x| ∂reference 2 Q) =
    ∫ x, |evidence ν X U (J ∪ Q) D A (fill Q (p,x)) - evidence ν X U J D A p|
      ∂reading ν X U J D ∅ p Q := by
  rw [← integral_const_mul,integral_reading_density ν X D ∅ p hq]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← abs_of_pos (evidence_pos ν X U J D A p), ← abs_mul,
    abs_of_pos (evidence_pos ..), mul_sub,evidence_next]
  rw [← abs_of_pos (nextDensity_pos ν X U J D ∅ p Q x), ← abs_mul,
    abs_of_pos (nextDensity_pos ..), mul_sub,mul_comm (evidence ν X U J D A p)]

theorem weighted_variation_le (hq : Q ⊆ U \ J) :
    evidence ν X U J D A p *
      (∫ x, |nextDensity ν X U J D A p Q x - nextDensity ν X U J D ∅ p Q x| ∂reference 2 Q) ≤
      2 * deviation ν X U J D A p Q := by
  rw [variation_eq ν X D A p hq]
  let f := fun x => evidence ν X U (J ∪ Q) D A (fill Q (p,x))
  let L := evidence ν X U J D A p
  let μ := reading ν X U J D ∅ p Q
  have hc : Continuous f := continuous_evidence_next ..
  have hi : Integrable (fun x => |f x - 1|) μ :=
    (hc.sub continuous_const).abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ ≤ ∫ x, (|f x - 1| + |L - 1|) ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        (hi.add (integrable_const _))
      exact ae_of_all _ fun x => by
        change |f x - L| ≤ |f x - 1| + |L - 1|
        rw [abs_sub_comm L 1]
        exact abs_sub_le (f x) 1 L
    _ = deviation ν X U J D A p Q + |L - 1| := by
      rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]
      rfl
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add le_rfl (evidence_sub_one_le ν X D A p hq)

theorem variation_le (hq : Q ⊆ U \ J) (he : deviation ν X U J D A p Q ≤ 1 / 2) :
    (∫ x, |nextDensity ν X U J D A p Q x - nextDensity ν X U J D ∅ p Q x| ∂reference 2 Q) ≤
      4 * deviation ν X U J D A p Q := by
  have hl : 1 / 2 ≤ evidence ν X U J D A p := by
    linarith [(abs_le.mp ((evidence_sub_one_le ν X D A p hq).trans he)).1]
  have hv := (mul_le_mul_of_nonneg_right hl (integral_nonneg fun _ => abs_nonneg _)).trans
    (weighted_variation_le ν X D A p hq)
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
