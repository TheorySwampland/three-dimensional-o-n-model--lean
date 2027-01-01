module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Condition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Paired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Spacious

/-! Select the complete localized insertion directly from the physical high projection and graded curve, before choosing a finite support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Acceleration.Start.Local (Coefficients PeriodReadout)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Critical
open scoped Classical Topology

namespace Bare.Rooted

variable {κ ι : Type} [Nonempty κ] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096


open Start.Transfer.RealArc (Rates)
open Start.Seam (Full)

theorem full_insertion (hsp : t.spacious) (hcost : X.F.cost = t.gain.a * t.frame.cost)
    (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10)
    {x : ℝ → Table.Map t.frame.Tone} (v : ℝ → Fin r → ℝ)
    (h₀ : x 0 = t.frame.slice t.gain.sheet μ.width) (hx : AnalyticAt ℝ x 0)
    (hv : AnalyticAt ℝ v 0) {R U : ℝ} (hr : 0 < R) (hu : R/2 < U) (hu' : U ≤ 1) :
    let X₀ := X.atWidth μ (hw.le.trans hθ)
    let N := {t.tuning with normal := t.result.normal, vacuum := t.result.vacuum}
    let E := (paired_widths t J hw hθ h₀ hx).1
    ∃ (K b : ℝ) (hK : 0 ≤ K), Room.Ample X₀.F N K ∧ Start.Contact.Setup X₀.F N U ∧
      Start.Transfer.Bulk.Size X₀.F U R b ∧
      ∃ (C : Rates) (M : ℝ), ∀ᶠ z in 𝓝 (0:ℝ),
        Nonempty (Full E t.result.solution hK t.gain.one v U R C M z) := by
  intro X₀ N E
  have hA : Room.Ample t.frame N t.frame.bound := hsp.ample
  obtain ⟨K,b,hK,h,hS,hB⟩ := Start.Seam.setup J.period J.long J.protect J.ends hA
    X.valid.fit (t.placement (1/3) le_rfl) hr hu hu'
  exact ⟨K,b,hK,h,hS,hB,Start.Seam.full t.result.solution v h hS hK hB hv t.gain E
    t.result.valid.fit hcost J.protect hx h₀⟩

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
