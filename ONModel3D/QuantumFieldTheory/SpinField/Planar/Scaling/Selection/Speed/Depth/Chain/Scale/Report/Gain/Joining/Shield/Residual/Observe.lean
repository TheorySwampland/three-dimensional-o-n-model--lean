module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Exposure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

/-! Read the retained exterior against the entire fine-letter test before any conditioning. In particular, the dropped factors remain present in the denominator. -/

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

open Translation.Reversal (evaluate)

variable {f g : Finset Site → ℂ}

include a in
theorem external_packet (hl : L.Separate)
    (hm : Marginal L k ρ.kernel (entries ((regroup P m).draw μ) (M₀).leaf)
      (fun z => mixed ρ.kernel K k z.val)
      (entries T.base L.leaf) (fun z => topRule ρ.kernel K z.val))
    (hv : T.zone ⊆ L.leaf) (ht : Positive T t)
    (h : ∀ i, p.factor i = Precision.Chart.price T t i.val)
    (D : Finset ↥L.leaf) (S : Finset (M₀).Index) (F : (↥S → B) → ℝ)
    (hg : T.partition t = Translation.Reversal.evaluate (t:ℂ) g T.zone)
    (hf : ((∫ ω, (∏ z ∈ Dᶜ, factor P ρ.kernel p hz z ω) *
      (Law.array (signals P M₀ ρ.kernel S ω)).mean F ∂μ.toMeasure : ℝ) : ℂ) =
        Translation.Reversal.evaluate (t:ℂ) f T.zone) :
    external P μ ρ.kernel p hz D S F = (Translation.Reversal.evaluate (t:ℂ) f T.zone / Translation.Reversal.evaluate (t:ℂ) g T.zone).re := by
  rw [external,deep_pressure P μ a K hz hl hm hv ht h,← hf,← hg,
    ← full_pressure ht,← Complex.ofReal_div,Complex.ofReal_re]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
