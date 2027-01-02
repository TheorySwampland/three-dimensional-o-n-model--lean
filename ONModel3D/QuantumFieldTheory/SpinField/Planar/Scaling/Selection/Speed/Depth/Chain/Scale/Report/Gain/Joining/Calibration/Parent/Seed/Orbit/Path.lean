module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Insertion

/-! Choose the full physical insertion at zero from the same positive chart and the same funded detector. The coefficient path and the experiment parameter remain independent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open High (Supply)
open High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Acceleration.Start.Local (Coefficients PeriodReadout)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Critical
open scoped Classical Topology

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
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096


open Start.Transfer.RealArc (Rates)
open Start.Seam (Full)
open Precision.Seed.Bare.Rooted (paired_widths funded_insertion)

theorem path (hsp : t.spacious) (hcost : t.gain.a * t.frame.cost ≤ X.F.cost)
    (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10)
    {x : ℝ → Table.Map t.frame.Tone} (v : ℝ → Fin r → ℝ)
    (h₀ : x 0 = t.frame.slice t.gain.sheet μ.width) (hx : AnalyticAt ℝ x 0)
    (hv : AnalyticAt ℝ v 0) {R H δ : ℝ} {m a : ℕ}
    (g : Cluster.Scheme X.F u R H δ m a) :
    let X₀ := X.atWidth μ (hw.le.trans hθ)
    let N := {t.tuning with normal := t.result.normal, vacuum := t.result.vacuum}
    let E := (paired_widths t J hw hθ h₀ hx).1
    let U := R*(1/2+δ)
    ∃ (K b : ℝ) (hK : 0 ≤ K), Room.Ample X₀.F N K ∧ Start.Contact.Setup X₀.F N U ∧
      Start.Transfer.Bulk.Size X₀.F U R b ∧
      ∃ (C : Rates) (M : ℝ), Nonempty (Full E t.result.solution hK t.gain.one v U R C M 0) := by
  intro X₀ N E U
  have hu : R/2 < U := by
    unfold U
    linarith only [mul_pos g.geometry.step g.geometry.slack]
  obtain ⟨K,b,hK,h,hS,hB,C,M,hfull⟩ := funded_insertion t J hsp hcost hw hθ v h₀ hx hv
    g.geometry.step hu (g.room.trans (by linarith only [g.small]))
  exact ⟨K,b,hK,h,hS,hB,C,M,hfull.self_of_nhds⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
