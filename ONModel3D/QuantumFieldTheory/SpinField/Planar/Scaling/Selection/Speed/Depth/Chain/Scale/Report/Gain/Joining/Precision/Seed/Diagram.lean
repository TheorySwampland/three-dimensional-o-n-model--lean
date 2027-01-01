module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Print
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Diagram

/-! Remove the normalization of every legal tuned word of the graded
chart. Empty words and words outside the reference period are included. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Network Network.Flow
open Letter.Period.Magnetic
open Speed.Depth.Radial.Magnetic.Word
open MvPowerSeries

namespace Bare.Rooted

variable {κ : Type} {F : Frame κ} {o : F.Tables} {a : Grade.Gain F o}
    {r M : ℕ} {Z : Fin r → MvPowerSeries (Fin r) ℝ}
    {Y : Flow.Family → MvPowerSeries (Fin r) ℝ} {μ : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}

local notation "φ" => Mark.Trace.jet Z M

theorem ChartPrint.tone (h : ChartPrint a Z Y M μ x) (i : F.Tone) :
    (φ).take (fun z => (a.down ∘ x) z i) =
      Print.scaled F (fun w => Profile.reduce Z M (Y w)) μ.val i := by
  refine (h.ordinary i).trans ?_
  rw [Print.scaled,Print.scaled,map_mul,AlgHom.commutes]

theorem ChartPrint.word (h : ChartPrint a Z Y M μ x) (w : Flow.Family)
    (hl : Legal F.protect F.ratio.val w.2) (ht : F.Tuned w) :
    (φ).diagram o μ (a.down ∘ x) w =
      if w.1 = 0 then 1 else Profile.reduce Z M (Y (shrink F.ratio.val F.period F.period_pos w)) := by
  by_cases hn : w.1 = 0
  · rw [ite_eq_left hn]
    exact Print.diagram_empty hn
  rw [ite_eq_right hn]
  exact Print.diagram_nonempty ((a.down.analyticAt _).comp h.analytic) h.tone hn hl ht

local notation "R" => Letter.Period.Separated.Quotient Z M

theorem ChartPrint.printed [Fintype κ] (h : ChartPrint a Z Y M μ x)
    {b : Mark.Book κ} {L : Mark.Space R →ₗ[R] R} {D : Module.End R (κ → R)}
    (hf : Fit F) (hs : Mark.Similar (J := R) L)
    (hp : b.Printed (J := R) L D F (fun w => Profile.reduce Z M (Y w)))
    (he : ∀ w : Flow.Family, w.1 = 0 → Mark.moment (J := R) L w = (1:R)) :
    b.Printed (J := R) L D F ((φ).diagram o μ (a.down ∘ x)) :=
  Print.from_trace (J := R) hf hs hp he ((a.down.analyticAt _).comp h.analytic) h.tone

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
