module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Successor

/-! The order M chart needs response identities only at orders
strictly below M. The induction halves a positive width finitely often. -/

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

theorem chart_below (d : a.Reading s.response)
    (hz : ∀ i, constantCoeff (Z i) = 0)
    (hY : ∀ (v : Wide) i, constantCoeff (scaled F Y v.val i) = F.slice o v.width i)
    (M : ℕ) (hd : ∀ n < M, ∃ W, Joint.Arc.Bare s Z I Y n W)
    (hμ : 0 < μ.val) (hu : μ.val ≤ 1/10) :
    ∃ x, ChartPrint a Z Y M μ x := by
  induction M using Nat.strong_induction_on generalizing μ with
  | ind M ih =>
    have hdots (n : ℕ) (hn : n < M) : Joint.Arc.MeasuredDot Z (scaled F (a.raised Y) μ.val) n := by
      let v : Wide := ⟨μ.val/2,(half_pos hμ).le,(half_lt_self hμ).le.trans μ.le_one⟩
      have hv : 0 < v.val := half_pos hμ
      have hv' : v.val < μ.val := half_lt_self hμ
      obtain ⟨x,hx⟩ := ih n hn (fun j hj => hd j (hj.trans hn)) hv (hv'.le.trans hu)
      obtain ⟨W,hW⟩ := hd n hn
      exact response_dot d hz hv hv' hu hx hW
    obtain ⟨x,ha,hb,hs⟩ := Joint.Arc.of_dot hz (a.constant_raised hY μ) hdots
    exact ⟨x,chart_print ha hb hs⟩

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
