module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Readout

/-! Every spread vector is fixed. On a physical row the moving inverse Gram operator preserves that vector space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow Filter Critical
open Network.Eliminate (low Label)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Calibration.Symmetry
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

include J in
theorem fixed_lift :
    ∀ᶠ x in 𝓝 P₀, Sampled t η x → ∀ v,
      Experiment.Price.Fixed X.F (Joint.Change.lift t.result.solution η (spread sp e q)
        (t.gain.down x) v) := by
  have hu : Tendsto J.move (𝓝 P₀) (𝓝 X.base) := by
    rw [Calibration.High.Supply.base,← J.initial]
    exact J.move.continuous.tendsto _
  have he := J.ends.trans t.book_ends
  filter_upwards [ordinary_dual t J,hu.eventually (mounted sp e X t he)] with x hd hx hs v
  obtain ⟨w,hw⟩ := real_transport t J hs
  have ha := hx w hw
  refine Experiment.Price.fixed_coordinates sp e (Experiment.Price.front sp e X t he) ?_
  intro g
  have hv (u : ι → ℝ) : rotate sp e g (spread sp e q u) = spread sp e q u := by
    let z := (chart q).symm u
    have hz : Eliminate.bandTurn sp.system sp.orthogonal g (includeBand sp z) =
        includeBand sp z := Subtype.ext (z.property.2 g)
    change rotate sp e g (chart e (includeBand sp z)) = chart e (includeBand sp z)
    rw [Experiment.Price.rotate_apply,ContinuousLinearEquiv.symm_apply_apply,hz]
  have hD (z : κ → ℝ) : rotate sp e g ((X.gram (J.move x))⁻¹ʳ z) =
      (X.gram (J.move x))⁻¹ʳ (rotate sp e g z) :=
    congrArg (fun A : Slot.Block κ => A z) (inverse_commutes (ha.gram g)).eq
  rw [Joint.Change.lift,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    hd,hD,hv]

theorem Sampled.widen {x : Z} (hw : η.val ≤ θ.val) (hx : Sampled t η x) :
    Sampled t θ (t.frame.widen η.val θ.val x) := by
  obtain ⟨ν,K,δ,U,hν,ho,hg,hp⟩ := hx
  refine ⟨ν,K,δ,U,hν,ho,hg,?_⟩
  rw [Calibration.High.Reprice.Transport.actual_widen t.gain t.result.solution.steady hw]
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
