module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Charges
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Shifted

/-! Conditioning on the ring sees the same input after any enclosed Gibbs update. This gives an exact identity on every positive report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

set_option maxHeartbeats 1400000

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Reference Recovery.Letter
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open Real Filter Finset
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {m N j d k n L l u D : ℕ} {p x y : Site}
    {a : Signal.Mark} {ρ q r τ R : Spacing}
    {B C M α β δ η K : ℝ}

open StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open Block (region)
open Recovery.Layer.Band.Tree (combine iterate)
open TreeJet (Model Kernel Measured)
open TreeJet.Replace (relocate)
open TreeJet.Thick (forecast)
open TreeJet.Elevation (height)

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Sensor A 0 L} {S : Finset Site} {Q : Model (↥S → A)}
    {W : Kernel (↥S → A) J} {V : Kernel (↥S → A) I}
    {F G X : Observable} {z : Site} {U : Finset Site} {H : ℝ}

def atWall (W : Kernel (↥S → A) J) (P : Sensor A 0 L) (y : Site) (o : J) : Observable :=
  W.obs P o ∘ StatisticalMechanics.shift (-y)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem wall_test (W : Kernel (↥S → A) J) (P : Sensor A 0 L) (y : Site) (o : J) :
    Test (atWall W P y o) 1 :=
  (W.obs_test P o).comp (StatisticalMechanics.continuous_shift _).measurable

theorem wall_charge (hν : IsFreeBoundaryState betaChi ν)
    (hq : Measured P ν Q) (W : Kernel (↥S → A) J) (y : Site) (o : J) :
    (∫ σ, atWall W P y o σ ∂ν.toMeasure) = Q.charge W o := by
  have hv : MeasurePreserving (StatisticalMechanics.shift (-y)) ν.toMeasure ν.toMeasure :=
    (Threshold.state_of_free hν).stationary _
  unfold atWall
  simp only [Function.comp_apply]
  rw [← integral_map hv.aemeasurable (W.obs_measurable P o).aestronglyMeasurable,hv.map_eq]
  exact W.obs_charge P Q hq o

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem forecast_at (hν : IsFreeBoundaryState betaChi ν)
    (P : Sensor A 0 L) (hw : W.Uses (U : Set Site)ᶜ) (hz : Enclosed L n z U)
    (hX : IsBoundedObservable X) (y : Site) :
    forecast ν (W.obs P) (relocate z X) =
    forecast ν (atWall W P y) (relocate (z-y) (predict n X)) := by
  have hv : IsBoundedObservable (predict n X) := hX.gibbsAverage _
  have he : relocate z (predict n X) ∘ StatisticalMechanics.shift (-y) =
      relocate (z-y) (predict n X) := by
    funext σ
    apply congrArg (predict n X)
    funext w
    simp only [StatisticalMechanics.shift,sub_eq_neg_add,add_assoc]
  unfold atWall
  rw [← he,TreeJet.Thick.forecast_shift (G := relocate z (predict n X)) hν _
    (W.obs_measurable P) (hv.translate z).1]
  funext o
  have hY : IsBoundedObservable (W.obs P o) := ⟨(W.obs_test P o).1,1,(W.obs_test P o).2⟩
  have hh := (TreeJet.Replace.full hν _).at_site hX hY (hz.outside P hw o)
  unfold forecast
  exact congrArg (· / (∫ σ, W.obs P o σ ∂ν.toMeasure))
    (by simpa only [mul_comm] using hh)

theorem observed (hν : IsFreeBoundaryState betaChi ν)
    (hq : Measured P ν Q) (hw : W.Uses (U : Set Site)ᶜ)
    (hv : V.Uses ↑U) (hp : ∀ o, 0 < Q.charge W o)
    (f : I → ℝ) (he : V.value P f = relocate z X)
    (hz : Enclosed L n z U) (hX : IsBoundedObservable X) (y : Site) :
    Q.average W V f = forecast ν (atWall W P y) (relocate (z-y) (predict n X)) := by
  rw [← forecast_at hν P hw hz hX y,← he]
  funext o
  rw [TreeJet.Thick.forecast,TreeJet.Thick.joint P Q hq hw hv disjoint_compl_left hp,
    W.obs_charge P Q hq,mul_comm,mul_div_cancel_right₀ _ (hp o).ne']

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem true_forecast (hν : IsFreeBoundaryState betaChi ν)
    (P : Sensor A 0 L) (hw : W.Uses (U : Set Site)ᶜ)
    (hz : Enclosed L n z U) (hy : Enclosed L n y U)
    (q : Spacing) (i : Fin 2) :
    forecast ν (atWall W P y) (predict n (TreeJet.Thick.origin hν q i)) =
      forecast ν (atWall W P y) (relocate (z-y) (predict n (trueLeg hν q (y-z) i))) := by
  have h₀ : IsBoundedObservable (trueLeg hν q (y-z) i) :=
    (IsBoundedObservable.of_continuous (Magnet.continuous_spinAt _ _)).smul _
  have h₁ : relocate z (trueLeg hν q (y-z) i) = relocate y (TreeJet.Thick.origin hν q i) := by
    funext σ
    simp [relocate,trueLeg,TreeJet.Thick.origin,Magnet.spinAt,StatisticalMechanics.shift]
  have h₂ : ∀ X : Observable, relocate (y-y) X = X := by
    intro X
    funext σ
    apply congrArg X
    funext w
    simp [StatisticalMechanics.shift]
  rw [← forecast_at hν P hw hz h₀ y,h₁,
    forecast_at hν P hw hy (TreeJet.Thick.origin_bounded ..) y,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
