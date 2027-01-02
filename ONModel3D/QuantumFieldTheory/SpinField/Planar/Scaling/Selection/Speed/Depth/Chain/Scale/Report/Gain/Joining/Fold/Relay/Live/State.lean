module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Seminorm

/-! Control the state price of the measured child by its charge on the original ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Live

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open TreeJet (Kernel Measured Model)
open Restore.Terminal (Comparison)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L d : ℕ} {y : Site} {P : Sensor A 0 L}
    {S : Finset Site} {Q : Model (↥S → A)} {W : Kernel (↥S → A) J}
    {f g : J → ℝ} {G D Z η δ ε : ℝ}

theorem state_price (hν : IsFreeBoundaryState betaChi ν)
    (hm : Measured P ν Q) (hc : Comparison P Q W y d f g G δ) :
    wallReading ν (W.shifted P y f - W.shifted P y g) d ≤ δ := by
  rw [← W.shifted_sub]
  have h := (preservesWall_state hν d).bound ((W.shifted_bounded P y (f-g)).integrable ν)
  refine h.trans ((integral_mono ((W.shifted_bounded P y (f-g)).integrable ν).abs
    ((W.shifted_bounded P y (fun o => |(f-g) o|)).integrable ν)
      (W.shifted_abs P y (f-g))).trans ?_)
  rw [← TreeJet.mean_eq W P hν hm]
  exact hc.charge

theorem reading_step {X Y Z : Observable} (hw : PreservesWall ν d)
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y) (hz : IsBoundedObservable Z)
    (ha : wallReading ν (Y-X) d ≤ η) (hb : wallReading ν (Z-Y) d ≤ δ)
    (he : η+δ ≤ ε) : wallReading ν (Z-X) d ≤ ε := by
  have h := hw.add_le ((hz.sub hy).integrable ν) ((hy.sub hx).integrable ν)
  rw [sub_add_sub_cancel] at h
  exact h.trans ((add_le_add hb ha).trans ((add_comm _ _).trans_le he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Live
end
