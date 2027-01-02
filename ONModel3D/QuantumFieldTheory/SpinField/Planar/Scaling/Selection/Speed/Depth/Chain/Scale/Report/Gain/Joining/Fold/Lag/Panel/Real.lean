module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Bias

/-! Use one measured cylinder law and its actual local coefficient rows on any finite support. The test may be lifted to any larger available panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Finset Filter PowerSeries WordJet Reference Actual Actual.Ancestor
open Meet.Reading (positive project)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {t j n M k : ℕ} {q : Letters A} {S : Finset Site}
    {F : ℕ → X → Reverse.Row A M} {u : Row (Test.tests A) X}
    {Q : Meet.Reading.Sample (Test.tests A) q}

omit [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ X] in
theorem real_read (a : Test.Dual A) (u : Row (Test.tests A) X) (x : X)
    (f : (↥S → A) → ℝ) (j k : ℕ) :
    coeff k (Lag.read (localWords a u) 0 j x (fun w => C (f w))) =
      (u.law a k (fun _ => x)) ((Test.tests A).expand S f) := by
  rw [Lag.read,map_sum,Meet.Reading.Tests.expand,map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [coeff_mul_C,Profile.ray,coeff_mk,localWords,
    ContinuousLinearMap.compFormalMultilinearSeries_apply',Meet.Reading.Tests.entry,
    map_smul,smul_eq_mul,mul_comm]

def Displays (u : Row (Test.tests A) X) (F : ℕ → X → Reverse.Row A M) (k : ℕ) : Prop :=
  ∀ i < k, ∀ x, u.terms (i+1) (fun _ => x) = Reverse.extend (F i x)

omit [FiniteDimensional ℝ X] in
theorem Displays.real_read (h : Displays u F k) (Q : Meet.Reading.Sample (Test.tests A) q)
    (x : X) (f : (↥S → A) → ℝ) (hi : S ⊆ box n) (hn : n ≤ M)
    (j d : ℕ) (hd : d ≤ k) :
    coeff d (Lag.read (localWords Q.law u) 0 j x (fun w => C (f w))) =
      coeff d (Advance.weighted (Update.average Q.positive M) (fun i => F i x)
        (fun w => C (Reverse.lift hn (f ∘ project hi) w))) := by
  rw [Panel.real_read]
  cases d with
  | zero =>
    rw [Row.law_zero,Advance.weighted_zero]
    simp only [coeff_zero_eq_constantCoeff_apply,constantCoeff_C]
    rw [Update.Clip.average_lift,Update.Clip.average_sample,
      Meet.Reading.Tests.expand_refine _ hi]
    simp only [Meet.Reading.Tests.expand,map_sum,map_smul,
      Meet.Reading.Sample.law_word]
  | succ d =>
    rw [Row.law_succ,h d hd x,Reverse.extend_apply,Reverse.crop_lift hi hn,
      Advance.weighted_real]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
