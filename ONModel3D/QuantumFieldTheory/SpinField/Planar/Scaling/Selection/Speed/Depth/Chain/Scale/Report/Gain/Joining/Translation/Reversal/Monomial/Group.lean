module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Rebase.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Coarsen

/-! The inherited private floor for a whole child word depends only on the fixed block size, independently of the tested positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset MeasureTheory Reference
open UniqueCFT.Report (Law)
open Shield.Frontier.Letter (Base)
open Shield.Frontier.Letter.Physical.TreeLaw (sensor_pos)
open scoped Classical
variable {A Ω : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace Ω] (P : Reference.Sensor Ω A) (μ : ProbabilityMeasure Ω)
    {κ : ℝ} {M : Finset Site}

open Critical
open Recovery.Letter (Word)
open Experiment.Reading (groupedReader grouped_read)
open Selection.Letter.Packet.Field (Realizes rebase)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Restart.Tagged
variable {W : Reader A} (Q : FieldLaw 2) (Δ : ℝ) (m : ℕ)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem grouped_floor (hκ : 0 < κ) (h : ∀ ω w, κ ≤ (W.law ω).mass w)
    (ω : Field 2) (i : Site) (w : Word A m) :
    κ^(box m).card ≤ ((groupedReader W Δ m).sensor.read ω i).mass w := by
  rw [grouped_read]
  refine le_trans ?_ (prod_le_prod₀ (s := (univ : Finset ↥(box m))) (fun _ _ => hκ.le)
    (fun j _ => h _ (w j)))
  rw [prod_const,card_univ,Fintype.card_coe]

theorem grouped_base (hκ : 0 < κ) (h : ∀ ω w, κ ≤ (W.law ω).mass w) (M : Finset Site) :
    let P := (groupedReader W Δ m).sensor
    Base Q.toMeasure (readings P M) (sensorLaw P Q M) (κ^(box m).card) := by
  obtain ⟨w⟩ := (W.law 0).nonempty
  have h₁ := (h 0 w).trans ((W.law 0).le_one w)
  exact sensor_base _ _ (pow_pos hκ _) (pow_le_one₀ hκ.le h₁) (grouped_floor Δ m hκ h) M

theorem realized_base {q : Letters A} {K : Channel (width m) A} {a : ℝ}
    {ν : FieldLaw 2} (hW : Realizes ν Δ K q W a) (c : Spacing) :
    let P := (groupedReader (rebase Q c W) Δ m).sensor
    ∃ δ > (0:ℝ), ∀ M : Finset Site,
      Base Q.toMeasure (readings P M) (sensorLaw P Q M) δ := by
  obtain ⟨κ,hκ,h⟩ := hW.positive
  exact ⟨κ^(box m).card,pow_pos hκ _,fun M =>
    grouped_base Q Δ m hκ (W := rebase Q c W) (fun _ w => h _ w) M⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
