module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Compress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Lower

/-! The denominator of a fine antichain is the original pressure. Projection is needed only on the unmarked side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw


open Finset hiding expect
open scoped Classical
open MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Translation (Tilt Positive weight)
open Reflect.Readout (expect)
attribute [local instance 2000] indexDecidable stopDecidable

variable {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m k : ℕ} {L : Experiment.Layout m} {T : Tilt (Word B m)} {t : ℝ}
    {p : Experiment.PricesAt B m L.leaf}
open Critical
open Experiment.Reading (regroup)
variable {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    (P : Reference.Sensor (Field 2) B) (μ : FieldLaw 2)
    (a : Balance.Track B ρ J b G) (K : Rules B m)
    (hz : ∀ z ∈ L.leaf, (k+1,z) ∈ (L.grow (k+1)).nodes)
local notation "M₀" => L.grow (k+1)

include a in
theorem deep_pressure (hl : L.Separate)
    (hm : Marginal L k ρ.kernel (entries ((regroup P m).draw μ) (M₀).leaf)
      (fun z => mixed ρ.kernel K k z.val)
      (entries T.base L.leaf) (fun z => topRule ρ.kernel K z.val))
    (hv : T.zone ⊆ L.leaf) (ht : Positive T t)
    (h : ∀ i, p.factor i = Precision.Chart.price T t i.val) :
    (∫ ω, ∏ z, factor P ρ.kernel p hz z ω ∂μ.toMeasure) = expect T.base (Translation.weight T t) := by
  rw [← partition P μ (t := a) (K := K) (p := p) (hz := hz) (L.grow_separate hl _)]
  exact ((hm ((fun y : ↥L.leaf → Word B m => ∏ z, p.factor z (y z)) ∘ root)).1).trans
    (price_root ρ.kernel K hv ht h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
