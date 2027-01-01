module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Diagram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Repriced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Trace

/-! Recover the original normalized sample by the same inverse price
as in the positional insertion. A compatible printed functional then
works on the entire set of legal period words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Critical Network Network.Flow Filter Acceleration
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Network.Eliminate (low)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Mobius.Table (Kit diagram)
open Network.Diagram (Graph)

namespace Bare.Rooted

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {η μ : Wide} {N : Tuning κ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    {z : Realization F N (normalizedKernel Q) Δ k f g D}
    {bound : Network.Diagram.Weight.Bound F.cost (fun ω : Graph F.protect F.ratio.val =>
      diagram (normalizedKernel Q) Δ k F.ratio.val ω.2.val)}
    {t : Network.Flow.Grade.Gain F (baseline F.period z.sound F.cost_pos bound)}
    {X : Supply κ Q Δ p d u η} (J : Transport z bound t X)
    {V : Flow.Family → ℝ}

local notation "O" => baseline F.period z.sound F.cost_pos bound

set_option maxHeartbeats 800000

open Speed.Depth.Radial.Magnetic.Word

variable {r M : ℕ} {Z : Fin r → MvPowerSeries (Fin r) ℝ}
    {Y : Flow.Family → MvPowerSeries (Fin r) ℝ}
    {x : (Fin r → ℝ) → Table.Map F.Tone}

local notation "φ" => Mark.Trace.jet Z M
local notation "R" => Letter.Period.Separated.Quotient Z M

theorem recovered_word (hv : Steady F.cost F.period_pos O V)
    (h : ChartPrint t Z Y M μ x) (w : Flow.Family)
    (hl : Legal F.protect F.ratio.val w.2) (ht : F.Tuned w) :
    (t.a⁻¹)^count w.2 • (φ).diagram X.o μ (J.move ∘ x) w =
      if w.1 = 0 then 1 else Profile.reduce Z M (Y (shrink F.ratio.val F.period F.period_pos w)) :=
  (J.diagram_recovered (φ) hv μ h.analytic w).trans (h.word w hl ht)

theorem recovered_print (hv : Steady F.cost F.period_pos O V)
    (h : ChartPrint t Z Y M μ x)
    {b : Mark.Book κ} {L : Mark.Space R →ₗ[R] R} {U : Module.End R (κ → R)}
    (hs : Mark.Similar (J := R) L)
    (hp : b.Printed (J := R) L U F (fun w => Profile.reduce Z M (Y w)))
    (he : ∀ w : Flow.Family, w.1 = 0 → Mark.moment (J := R) L w = (1:R)) :
    b.Printed (J := R) L U F (fun w => (t.a⁻¹)^count w.2 • (φ).diagram X.o μ (J.move ∘ x) w) := by
  have hh : (fun w : Flow.Family => (t.a⁻¹)^count w.2 • (φ).diagram X.o μ (J.move ∘ x) w) =
      (φ).diagram O μ (t.down ∘ x) := funext (J.diagram_recovered (φ) hv μ h.analytic)
  rw [hh]
  exact h.printed z.fit hs hp he

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
