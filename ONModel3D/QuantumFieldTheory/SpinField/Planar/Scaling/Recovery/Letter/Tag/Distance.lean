module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Propagation

/-! The one-site distance in the full state pays for the next
comparison of a transported marker with its sine target. The
statement also applies to either of the two colors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag

open MeasureTheory Layer.Match
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {L : ℕ} {e : Gain} {t δ : ℝ} {w : Site → ℝ}
    {P Q : Sensor (A × Bits) 0 L} {ν : ProbabilityMeasure Ω}

theorem average_dist (P Q : Sensor (A × Bits) 0 L) (j : Fin 2) (σ : Ω) :
    |average P j σ - average Q j σ| ≤ P.distance Q 0 σ := by
  rw [average,average,Law.mean,Law.mean,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ => ?_)
  rw [← sub_mul,abs_mul,abs_mark,mul_one]

theorem Calibrated.bound (hq : Calibrated Q e t w)
    (h : (∫ σ, P.distance Q 0 σ ∂ν.toMeasure) ≤ δ) (j : Fin 2) :
    (∫ σ, |Tag.average P j σ - e.val * Real.sin (t * magnetic (box L) w j σ)| ∂ν.toMeasure) ≤ δ := by
  simp_rw [← hq.average]
  exact (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    ((P.distance_test Q 0).integrable _) (.of_forall (average_dist P Q j))).trans h

theorem Calibrated.initial (hq : Calibrated Q e t w) (ν : ProbabilityMeasure Ω)
    (hd : 0 ≤ δ) (j : Fin 2) :
    (∫ σ, |Tag.average Q j σ - e.val * Real.sin (t * magnetic (box L) w j σ)| ∂ν.toMeasure) ≤ δ := by
  simpa only [hq.average,sub_self,abs_zero,integral_zero] using hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag
