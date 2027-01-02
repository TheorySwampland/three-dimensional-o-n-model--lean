module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Price

/-! Use the fixed disclosed history on the full stationary locus with the same moving base on each lifted parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open MeasureTheory Filter Reference StatisticalMechanics NonGaussian Carrier
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open History (Stage Disclosure)
open Passage.Cover (Canonical)
open scoped Classical Topology
variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Balance.Book (Word A m) U} {s : List (Stage (Word A m × U))}
    {t : Balance.Track A r J b G}
    {K : Channel (width m) A}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096


open Spectrum (Base)
open Depth.Radial.Magnetic.Word.Restore

variable {X I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [Fintype I] {φ : X → I → ℝ} {q : X → Letters A}
    {β : Group3 →* Equiv.Perm A} {a : Rates} {o : Passage.Parameters} {T η ρ : ℝ}

theorem on_directions (ha : ∀ i, AnalyticAt ℝ (fun z => φ z i) 0) (h₀ : φ 0 = 0)
    (hb : ∀ᶠ z in 𝓝[{z | φ z = 0}] (0:X), Base β K (q z))
    (hr : ∀ y, Admits a ν β K t s y → o.Realizes ν β K t s y)
    (h : ∀ {ι : Type} [Fintype ι] (π : (ι → ℝ) → X), AnalyticAt ℝ π 0 → π 0 = 0 →
      ∀ᶠ b : ℝ in 𝓝 0, ∀ v : Direction φ π, Base β K (q (π (b • v.val))) →
        Admits a ν β K t s (q (π (b • v.val))) ∧ Product.Paid (q (π (b • v.val))) T η ρ 1) :
    ∀ᶠ z in 𝓝[{z | φ z = 0}] (0:X), o.Realizes ν β K t s (q z) ∧ Product.Paid (q z) T η ρ 1 := by
  refine Direction.lift ha h₀ ?_
  intro ι hι π hπ hz
  filter_upwards [Direction.near ha hπ hz hb,h π hπ hz] with b hb' hu v
  obtain ⟨had,hpaid⟩ := hu v (hb' v)
  exact ⟨hr _ had,hpaid⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
