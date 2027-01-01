module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Print
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Detect

/-! Reconstruct a single positive-width analytic chart from the
finite response equations. It works for every larger admissible slice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow
open Letter.Period
open Magnetic.Germ (sample)
open Magnetic.Print (scaled)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open MvPowerSeries

namespace Bare.Rooted

variable {κ : Type} {F : Frame κ} {o : F.Tables} {a : Grade.Gain F o}
    {r M : ℕ} {Z I : Fin r → MvPowerSeries (Fin r) ℝ}
    {Y : Flow.Family → MvPowerSeries (Fin r) ℝ} {μ θ : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4096

variable {τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {V : Flow.Family → ℝ} {s : F.Solvable τ N r o V}

theorem representative (d : a.Reading s.response)
    (hz : ∀ i, constantCoeff (Z i) = 0)
    (hY : ∀ (v : Wide) i, constantCoeff (scaled F Y v.val i) = F.slice o v.width i)
    (hd : ∀ n, ∃ W, Joint.Arc.Bare s Z I Y n W)
    (hμ : 0 < μ.val) (hu : μ.val ≤ 1/10) (M : ℕ) :
    ∃ x : (Fin r → ℝ) → Table.Map F.Tone,
      ChartPrint a Z Y M μ x ∧
        ∀ θ : Wide, μ.val ≤ θ.val → ChartPrint a Z Y M θ (F.widen μ.val θ.val ∘ x) := by
  have ht := d.available hz hY hd M
  obtain ⟨x,hx,h₀,hs⟩ := Joint.Arc.at_width hz (a.constant_raised hY) ht hμ hu
  have h := chart_print (a := a) (μ := μ) hx h₀ hs
  exact ⟨x,h,fun _ hw => h.widen s.steady hw⟩

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
