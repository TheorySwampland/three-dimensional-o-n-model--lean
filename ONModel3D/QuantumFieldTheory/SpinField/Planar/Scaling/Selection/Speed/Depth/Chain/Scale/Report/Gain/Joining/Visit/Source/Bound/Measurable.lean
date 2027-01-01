module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Bound.Price

/-! A rescaled chart gives a measurable representative before any continuity assertion on the positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (Data Heights KernelBound)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}
    (y : Survey u o η)
    {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}
    {I : Type*} {l : Filter I} {z : I → (Fin r → ℝ)} {P : I → FieldLaw 2}

open QFTInfra.Foundation (Point Config)
open MeasureTheory Finset
open Slot (shrinkBy)
open Letter.Period.Magnetic.Initial (Layout Good Admissible good)
open Letter.Period.Magnetic.Packing (Points)

variable {n : ℕ} {q R d : ℝ} {b : Spacing} {p : ℤ}
    (L : Initial.Layout F R q) (c : Fin n → Fin 2)

theorem measurable_reweighted (b : Spacing) (ξ : Fin r → ℝ) :
    Measurable (fun x : Config 2 n =>
      Mark.datum o η y.x (shrinkBy b (L.family c (b.val⁻¹ • x))) ξ /
        (∏ i, (b.val * (L.unitAt (b.val⁻¹ • x) i).val)^y.exponent ξ)) := by
  have hs : Measurable (fun x : Config 2 n => b.val⁻¹ • x) :=
    (continuous_const_smul b.val⁻¹).measurable
  have ht := (Slot.measurable_shrinkBy b).comp ((L.measurable_family c).comp hs)
  have hu : Measurable (fun x : Config 2 n =>
      (η.width,shrinkBy b (L.family c (b.val⁻¹ • x)))) := measurable_const.prodMk ht
  refine Measurable.div ((measurable_value (C := F.cost) F.period_pos
    (F.put o η.width (y.x ξ))).comp hu) ?_
  exact Finset.measurable_prod _ fun i _ =>
    ((measurable_subtypeVal.comp ((L.measurable_unitAt i).comp hs)).const_mul _).pow_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
