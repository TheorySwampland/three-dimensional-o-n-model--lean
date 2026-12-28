module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Disk
import NonzeroQFT.RegularityPropagation

/-! Average a bounded family of directional analytic continuations
over the physical separation ball. All orders of the averaged probe
use the same spatial growth exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Ball

open Metric MeasureTheory Set Filter
open QFTInfra.Foundation (Point)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (differentiableOn_integral_of_bounded_holomorphic)

/-- A section along each displacement, on one disk independent of
the direction and the order of differentiation. -/
def Chart (p : Point 2) (R K : ℝ) (ρ : Point 2 → ℝ) : Prop :=
  ∃ H : ℂ → Point 2 → ℂ,
    (∀ v ∈ unit, DifferentiableOn ℂ (fun z => H z v) (ball 0 2)) ∧
    (∀ z ∈ ball (0:ℂ) 2, AEStronglyMeasurable (H z) (volume.restrict unit)) ∧
    (∀ z ∈ ball (0:ℂ) 2, ∀ v ∈ unit, ‖H z v‖ ≤ K) ∧
    ∀ x ∈ Icc (0:ℝ) 1, ∀ v ∈ unit, H x v = ↑(ρ (p + (R*x) • v))

variable {p : Point 2} {R K : ℝ} {ρ : Point 2 → ℝ}

theorem Chart.probe (h : Chart p R K ρ) (hR : 0 < R) (hK : 0 ≤ K) (n : ℕ) :
    Probe n ((n+2).factorial * (2*K) / (1/2:ℝ) ^ (n+2))
      (localProbe volume (weight p R) ρ) := by
  obtain ⟨H,hd,hm,hb,he⟩ := h
  have hu : MeasurableSet unit := measurableSet_closedBall
  have hi : IsFiniteMeasure (volume.restrict unit) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  let G (z : ℂ) := unit.indicator (H z)
  have hg (z : ℂ) (hz : z ∈ ball (0:ℂ) 2) (v : Point 2) : ‖G z v‖ ≤ K := by
    by_cases hv : v ∈ unit
    · simpa only [G,indicator_of_mem hv] using hb z hz v hv
    simpa only [G,indicator_of_notMem hv,norm_zero] using hK
  have hI : DifferentiableOn ℂ (fun z => ∫ v in unit, G z v) (ball 0 2) := by
    refine differentiableOn_integral_of_bounded_holomorphic (μ := volume.restrict unit)
      (B := K) isOpen_ball
      (H := G) (fun v => ?_) (fun z hz => (hm z hz).indicator hu) hg
    by_cases hv : v ∈ unit
    · simpa only [G,indicator_of_mem hv] using hd v hv
    simp only [G,indicator_of_notMem hv]
    exact differentiableOn_const _
  let F (z : ℂ) := z * ((mass⁻¹:ℝ) * ∫ v in unit, G z v)
  refine probe_of_disk (F := F) (differentiableOn_id.mul (hI.const_mul _))
    (fun z hz => ?_) (fun x hx => ?_) n
  · have hv := norm_integral_le_of_norm_le_const (μ := volume.restrict unit) (f := G z)
      (Eventually.of_forall (hg z hz))
    rw [measureReal_restrict_apply_univ,show volume.real unit = mass from rfl] at hv
    have hp := positive
    unfold F
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    refine mul_le_mul (mem_ball_zero_iff.mp hz).le ?_ (by positivity) zero_le_two
    exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq
      (by rw [mul_left_comm,inv_mul_cancel₀ hp.ne',mul_one])
  · by_cases hx' : x = 0
    · simp [F,localProbe,hx']
    have hxt := lt_of_le_of_ne hx.1 (Ne.symm hx')
    have heq : (∫ v in unit, G x v) =
        ↑(∫ v in unit, ρ (p + (R*x) • v)) := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hu] with v hv
      simp only [G,indicator_of_mem hv,he x hx v hv]
    simp only [F,heq,localProbe,rescale p hR hxt,Complex.ofReal_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Ball
