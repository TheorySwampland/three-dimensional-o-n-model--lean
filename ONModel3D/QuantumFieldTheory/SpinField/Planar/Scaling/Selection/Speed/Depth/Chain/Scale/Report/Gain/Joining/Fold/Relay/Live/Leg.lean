module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Live.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Definition

/-! Transfer one original leg to the actual child with the same interior and free cube. -/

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

open TreeJet.Replace (Leg)

theorem improve (hν : IsFreeBoundaryState betaChi ν)
    (hm : Measured P ν Q) (hc : Comparison P Q W y d f g G δ)
    {X : Observable} (h : Leg ν X (W.shifted P y g) d Z η)
    (ho : DependsOn (W.shifted P y f) (box d : Set Site))
    (hG : G ≤ D) (hZ : Z ≤ D) (he : η+δ ≤ ε) :
    Leg ν X (W.shifted P y f) d D ε := by
  have hb := W.shifted_bounded P y f
  refine ⟨h.positive,h.original,h.inner,?_,ho,fun σ => (h.cap σ).trans hZ,?_,?_⟩
  · exact (W.value_test P (fun i => (hc.upper i).trans hG)).comp
      (StatisticalMechanics.continuous_shift (-y)).measurable
  · exact reading_step (preservesWall_state hν d) h.original h.bound hb h.state
      (state_price hν hm hc) he
  refine reading_step (wallKernel_preserves h.positive) h.original h.bound hb h.cube ?_ he
  rw [wallReading,← prediction_wall (hb.sub h.bound).1]
  exact hc.cube

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Live
end
