module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Pairing

/-! The actual private sensor supplies the full finite base, its point tests and their exact original probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset MeasureTheory Reference
open UniqueCFT.Report (Law)
open Shield.Frontier.Letter (Base)
open Shield.Frontier.Letter.Physical.TreeLaw (sensor_pos)
open scoped Classical
variable {A Ω : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace Ω] (P : Reference.Sensor Ω A) (μ : ProbabilityMeasure Ω)
    {κ : ℝ} {M : Finset Site}

def readings (M : Finset Site) (ω : Ω) (i : ↥M) : Law A := P.read ω i.val

def sensorLaw (M : Finset Site) : Law (↥M → A) where
  mass := entries (P.draw μ) M
  positive := sensor_pos P μ M
  total := Meet.Reading.total (P.draw μ) M

def indicator (p w : ↥M → A) := if w = p then (1:ℝ) else 0

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem indicator_unit (p w : ↥M → A) : indicator p w ∈ Set.Icc (0:ℝ) 1 := by
  unfold indicator
  split <;> exact ⟨by norm_num,by norm_num⟩

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem indicator_mean (q : Law (↥M → A)) (p : ↥M → A) : q.mean (indicator p) = q.mass p := by
  simp only [Law.mean,indicator,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]

theorem pin_mean (p : ↥M → A) :
    (sensorLaw P μ M).mean (indicator p) = entries (P.draw μ) M p :=
  indicator_mean _ _

theorem sensor_base (hκ : 0 < κ) (h₁ : κ ≤ 1)
    (hP : ∀ ω i w, κ ≤ (P.read ω i).mass w) (M : Finset Site) :
    Base μ.toMeasure (readings P M) (sensorLaw P μ M) κ :=
  ⟨hκ,h₁,fun ω i w => hP ω i.val w,fun i w => P.measurable i.val w,
    Meet.Mixing.Private.integral P μ M⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
