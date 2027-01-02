module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Token
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Raw.Mounted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Arm

/-! The same real stamp fixes the observed direction and makes the ordinary inverse commute with every signed cubic motion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel

open Network Network.Flow Filter Critical
open Network.Eliminate (low Label)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Calibration.Symmetry
open Calibration.Parent.Seed.Orbit (Token)
open Spherical.Moment (Signed)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Calibration.High.Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

open Joint.Change (dual pairing)
open Critical.Interaction (OrthogonalLaw Kernel)
open Experiment.Price (rotate)
local notation "Z" => Table.Map t.frame.Tone
local notation "o" => t.result.table
local notation "P₀" => t.frame.slice t.gain.sheet η.width
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

open Grade.Fixed (spread includeBand)
open Coordinate (chart)
open Acceleration.Start.Local (lifted PeriodReadout amplitude amplitude_apply Coefficients)

theorem observed :
    ∀ᶠ x in 𝓝 P₀, ∀ {K : Critical.Interaction.Kernel 2} {δ : ℝ},
      Token t X (J.move x) x K δ → Signed K →
      (∀ g, Commute (rotate sp e g) (dual t.result.solution η (t.gain.down x))) ∧
      ∀ v, Experiment.Price.Fixed X.F (Joint.Change.lift t.result.solution η
        (spread sp e q) (t.gain.down x) v) := by
  have hu : Tendsto J.move (𝓝 P₀) (𝓝 X.base) := by
    rw [Calibration.High.Supply.base,← J.initial]
    exact J.move.continuous.tendsto _
  have he := J.ends.trans t.book_ends
  filter_upwards [Turn.ordinary_dual t J,hu.eventually (Turn.Raw.mounted sp e X t he)]
    with x hd hx K δ z hs
  have ha := hx z.stamp z.book z.kernel z.exchangeable z.conformal hs
  have hD (g) : Commute (rotate sp e g) (dual t.result.solution η (t.gain.down x)) := by
    rw [hd]
    exact Turn.inverse_commutes (ha.gram g)
  refine ⟨hD,fun v => ?_⟩
  refine Experiment.Price.fixed_coordinates sp e (Experiment.Price.front sp e X t he) ?_
  intro g
  have hv (u : ι → ℝ) : rotate sp e g (spread sp e q u) = spread sp e q u := by
    let z := (chart q).symm u
    have hz : Eliminate.bandTurn sp.system sp.orthogonal g (includeBand sp z) =
        includeBand sp z := Subtype.ext (z.property.2 g)
    change rotate sp e g (chart e (includeBand sp z)) = chart e (includeBand sp z)
    rw [Experiment.Price.rotate_apply,ContinuousLinearEquiv.symm_apply_apply,hz]
  have hcomm (z : κ → ℝ) : rotate sp e g (dual t.result.solution η (t.gain.down x) z) =
      dual t.result.solution η (t.gain.down x) (rotate sp e g z) :=
    congrArg (fun A : Slot.Block κ => A z) (hD g).eq
  rw [Joint.Change.lift,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    hcomm,hv]

include J in
theorem paired {D : Slot.Block κ} (hd : ∀ g, Commute (rotate sp e g) D) :
    PairInvariant X.F (matrix X.F D) := by
  have he := J.ends.trans t.book_ends
  refine uniform_matrix (Experiment.Price.front sp e X t he) ?_ hd
  rw [rear_eq he]
  exact Mark.Group.Band.covariant_rear sp e ℝ (d := d₀) rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel
end
