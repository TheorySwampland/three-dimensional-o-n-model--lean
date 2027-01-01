module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Child

/-! On a fixed list of active prices, the marginal is the original product of daughter probabilities multiplied by the unchanged external reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw


open Finset MeasureTheory Reference Carrier Critical
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Translation (Tilt Positive)
open Shield.Zoom (signedMass signed_trial)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable

variable {B U : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m k : ℕ} {L : Experiment.Layout m} {T : Tilt (Word B m)} {t : ℝ}
    {Z : Finset Site} {p : Experiment.PricesAt B m Z}
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    (P : Reference.Sensor (Field 2) B) (μ : FieldLaw 2)
    (a : Balance.Track B ρ J b G) (hl : L.Separate)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)

theorem projected_mass {v : Field 2 → ℝ} (hv : Integrable v μ.toMeasure)
    (h : T.zone ⊆ Z) {Y : Finset Site} (hy : Y ⊆ T.zone)
    (x : ↥Y → Word B m) :
    Activation.Record.marginal T (signedMass (daughters P a hl hz) μ T.zone v) Y x =
      ∫ ω, (∏ z : ↥Y, (daughterLaw ρ.kernel (fixedRows P L ρ.kernel ω) (Cut.neutral L)
        ⟨(k+1,z.val),hz _ (h (hy z.property))⟩).mass (x z)) * v ω ∂μ.toMeasure := by
  rw [project_signed hv hy]
  refine integral_congr_ae (.of_forall fun ω => congrArg (· * v ω) ?_)
  refine prod_congr rfl fun z _ => ?_
  simp only [daughters,priceRow,dite_eq_left (h (hy z.property))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
