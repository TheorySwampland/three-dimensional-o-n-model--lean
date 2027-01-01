module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Exposure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Exterior

/-! Use a word of the actual unmarked child signals at the price level. Its masses are measurable in the original continuum field. -/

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

open Experiment.Reading (regroup)

def priceRow (P : Reference.Sensor (Field 2) B) (H : Word B m → Law B)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) (ω : Field 2) (z : Site) :=
  if h : z ∈ Z then daughterLaw H (fixedRows P L H ω) (Cut.neutral L) ⟨(k+1,z),hz z h⟩
  else (regroup P m).read ω z

include a hl in
theorem price_measurable (z : Site) (w : Word B m) :
    Measurable fun ω => (priceRow P ρ.kernel hz ω z).mass w := by
  by_cases h : z ∈ Z
  · simp only [priceRow,dite_eq_left h]
    refine Finset.measurable_fun_prod _ fun i _ => ?_
    exact signal_measurable P L hl a (.inr ⟨(k,L.down k z i),L.closed k z (hz z h) i⟩) (w i)
  simp only [priceRow,dite_eq_right h]
  exact (regroup P m).measurable z w

def daughters (a : Balance.Track B ρ J b G) (hl : L.Separate)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) : Reference.Sensor (Field 2) (Word B m) where
  read := priceRow P ρ.kernel hz
  measurable := price_measurable P a hl hz

theorem factor_word (z : ↥Z) (ω : Field 2) :
    factor P ρ.kernel p hz z ω = ((daughters P a hl hz).read ω z.val).mean (p.factor z) := by
  simp only [factor,Cut.activity,daughters,priceRow,dite_eq_left z.property]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
