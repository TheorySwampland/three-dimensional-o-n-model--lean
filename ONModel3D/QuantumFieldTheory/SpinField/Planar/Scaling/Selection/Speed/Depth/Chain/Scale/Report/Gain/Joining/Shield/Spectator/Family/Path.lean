module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Path
import Mathlib.Tactic.Linarith

/-! Choose a common set of expansion prices for the full seam operator on every direction in the unit ball. -/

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

open Shield.Spectator

variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem uniform_path (hsp : t.spacious) (hcost : t.gain.a * t.frame.cost ≤ X.F.cost)
    (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10)
    {x : B → Table.Map t.frame.Tone} {b : B → B →L[ℝ] (Fin r → ℝ)}
    (h₀ : x 0 = t.frame.slice t.gain.sheet μ.width) (hx : AnalyticAt ℝ x 0)
    (hb : AnalyticAt ℝ b 0)
    (direction : V → B) (hd : ∀ i, ‖direction i‖ ≤ 1) {R H δ : ℝ} {m a : ℕ}
    (g : Cluster.Scheme X.F u R H δ m a) :
    let X₀ := X.atWidth μ (hw.le.trans hθ)
    let N := {t.tuning with normal := t.result.normal, vacuum := t.result.vacuum}
    let U := R*(1/2+δ)
    ∃ (K b₀ : ℝ) (hK : 0 ≤ K), Room.Ample X₀.F N K ∧ Start.Contact.Setup X₀.F N U ∧
      Start.Transfer.Bulk.Size X₀.F U R b₀ ∧
      ∃ (C : Rates) (M : ℝ), ∀ i,
        let E := (paired_widths t J hw hθ (Shield.Spectator.Family.along_zero h₀ (direction i))
          (Shield.Spectator.Family.along_analytic hx (direction i))).1
        let v := fun z : ℝ => b (z • direction i) (direction i)
        Nonempty (Full E t.result.solution hK t.gain.one v U R C M 0) := by
  intro X₀ N U
  have hu : R/2 < U := by
    unfold U
    linarith only [mul_pos g.geometry.step g.geometry.slack]
  have hA : Room.Ample t.frame N t.frame.bound := hsp.ample
  obtain ⟨K,b₀,hK,h,hS,hB⟩ := Start.Seam.setup J.period J.long J.protect J.ends hA
    X.valid.fit (t.placement (1/3) le_rfl) g.geometry.step hu
    (g.room.trans (by linarith only [g.small]))
  exact ⟨K,b₀,hK,h,hS,hB,Shield.Spectator.Family.funded_full t.result.solution h hS hK hB
    t.gain J.move (fun i => (paired_widths t J hw hθ (Shield.Spectator.Family.along_zero h₀ i)
      (Shield.Spectator.Family.along_analytic hx i)).1) t.result.valid.fit hcost J.protect
    h₀ hx hb hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
