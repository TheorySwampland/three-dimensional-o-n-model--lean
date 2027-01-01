module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Choices

/-! The actual finite renewal at the physical parameter takes measurable tests to measurable tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen

open Finset Network Network.Flow Acceleration
open Support (Space Fiber)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ}
    {X Z : Finset Site} {D V T : Finset (Finset Site)}

open Network.Eliminate (low)

variable {I J K : Type} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace K]

def Stable (L : N I →L[ℝ] N J) : Prop :=
  ∀ T : N J →L[ℝ] ℝ, Tested T → Tested (T.comp L)

theorem Stable.comp {A : N I →L[ℝ] N J} {B : N J →L[ℝ] N K}
    (hb : Stable B) (ha : Stable A) : Stable (B.comp A) :=
  fun T hT => ha _ (hb T hT)

theorem stable_id : Stable (ContinuousLinearMap.id ℝ (N I)) := fun _ h => h

theorem stable_reindex (f : I → J) (hf : Measurable f) : Stable (N.reindex f hf) :=
  fun _ h => Turn.tested_reindex f hf h

theorem Stable.cast {L : N I →L[ℝ] Space F u r X} (h : Stable L) (e : X = Z) :
    Stable (Acceleration.Cluster.castMap e L) := by
  subst Z
  exact h

theorem stable_arc [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η : Wide}
    (X₀ : Calibration.High.Supply κ Q Δ p d u η) (n : ℕ) (v : Table.Map X₀.F.Tone) :
    Stable (X₀.arc n v) := by
  intro T hT
  exact Calibration.High.Interpret.tested_raw X₀.h X₀.o v X₀.c _ n T hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
end
