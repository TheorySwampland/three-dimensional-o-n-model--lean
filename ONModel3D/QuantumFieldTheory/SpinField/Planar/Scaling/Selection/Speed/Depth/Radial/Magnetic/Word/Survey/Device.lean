module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Sensor

/-! Given one physical sample, draw all reports with one shared
input letter configuration. This law keeps the original spin
measure as its first marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference
open Meet.Erase (inputs rows)
open UniqueCFT.Report (Law)
open Signal (Mark)
open Profile (Panel)
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} (K : Channel b A)
    (Y : Signal.Mark → ℕ × Finset Site) (m : Fin 2 → A → ℝ)
    (w : List Signal.Mark)

open MeasureTheory ProbabilityTheory Real
open Meet.Mixing (mean)
open Meet.Mixing.Private (observe array)
open UniqueCFT.Observation (finiteLaw finiteLaw_probability integral_finiteLaw)
open scoped ProbabilityTheory ENNReal

variable {Ω : Type} [MeasurableSpace Ω] (U : Sensor Ω A) (μ : ProbabilityMeasure Ω)

local notation "V" => sites K Y w
local notation "R" => Record Y w A

def device (x : Ω) : Law R where
  mass v := observe U V (joint K Y w v) x
  positive v := by
    have := (array U V x).nonempty
    exact sum_pos (fun y _ => mul_pos ((array U V x).positive y) (joint_pos K Y w v y))
      univ_nonempty
  total := by
    simp only [observe,Law.mean]
    rw [sum_comm]
    simp only [← mul_sum,joint_sum,mul_one,Law.total]

theorem marginal (x : Ω) (i : Index w) (g : Output Y w A i → ℝ) :
    (device K Y w U x).mean (fun v => g (v i)) =
      ∑ z, observe U V (singleDraw K Y w i z) x * g z := by
  simp only [device,observe,Law.mean,sum_mul,mul_assoc]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  simp only [← mul_sum,single_test]

variable [MeasurableSpace A]

def reportKernel : Kernel Ω R where
  toFun x := finiteLaw (device K Y w U x).mass
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro t _
    simp only [finiteLaw, Measure.sum_apply_of_countable, smul_apply, smul_eq_mul, tsum_fintype]
    refine Finset.measurable_sum _ fun v _ => Measurable.mul (Measurable.ennreal_ofReal ?_) measurable_const
    exact Finset.measurable_sum _ fun y _ =>
      (Meet.Mixing.Private.measurable U V y).mul measurable_const

instance report_markov : IsMarkovKernel (reportKernel K Y w U) :=
  ⟨fun x => finiteLaw_probability (fun v => ((device K Y w U x).positive v).le)
    (device K Y w U x).total⟩

def outcome : Measure (Ω × R) := μ.toMeasure ⊗ₘ reportKernel K Y w U

instance outcome_probability : IsProbabilityMeasure (outcome K Y w U μ) := by
  unfold outcome
  infer_instance

theorem outcome_first : MeasurePreserving Prod.fst (outcome K Y w U μ) μ.toMeasure := by
  exact ⟨measurable_fst, Measure.fst_compProd ..⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
