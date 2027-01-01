module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Located
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Election
import Mathlib.Tactic.Linarith

/-! An arbitrary safe common pole gives the same scalar as the
measurable election. The proof does not require tuning the radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Magnetic
open Speed.Depth.Radial.Magnetic.Word
open QFTInfra.Foundation (radius)
namespace Graph

variable {g : Graph} {A B d : ℝ} {z w : Atlas.Space}
local notation "P₀" => kinds g.word

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {t : Grade.Gain F o}
    {b : Book κ} {η : Wide} {C Δ : ℝ}

local notation "R" => F.ratio.val

set_option maxHeartbeats 1200000 in
theorem same_value (p : Grade.Sample t b η C A Δ) (hf : Fit F)
    (hp : g.Protected d R) (hd : 16*(F.protect*F.period) ≤ d)
    (hi : g.Internal d R) (hz : ‖z‖ = 1) (ht : g.Clearance (d/2) R z)
    (hw : ‖w‖ = 1) (hc : g.Clearance (d/2) R w) :
    g.value z b p.L p.D F = g.value w b p.L p.D F := by
  have hl := (span hf hd).1
  have hh : 32 ≤ d := by linarith only [hl,Book.bound hf]
  have he := agree p.data.conformal hz hw
  have ho := hp.schedule hc ht hl hf.one F.ratio_ge hw hz
  have h := carry_program b p.D F hz he
    (v := fun i => g.pole (pick (chained (P₀)) i))
    (a := draw (P₀) g.word.2)
    (fun _ => g.unit _) (placed_leg hz ht hc hi hh F.ratio_ge)
    (placed_wall ht hi hh F.ratio_ge) (placed_wall hc hi hh F.ratio_ge) ho
  rw [Grade.Sample.L,as_fixed,as_fixed]
  exact h.value he

theorem independence (p : Grade.Sample t b η C A Δ) (hf : Fit F)
    (hp : g.Protected d R) (hd : 16*(F.protect*F.period) ≤ d)
    (hi : g.Internal d R) (hw : ‖w‖ = 1) (hc : g.Clearance (d/2) R w)
    (hs : ∀ i, d*g.finalScale R i ≤ 1) :
    g.value (chosen d R g) b p.L p.D F = g.value w b p.L p.D F := by
  have hh : 2 ≤ d := by linarith only [(span hf hd).1,Book.bound hf]
  exact same_value p hf hp hd hi (chosen_norm ..) (hp.chosen_clear hh F.ratio_ge hs) hw hc

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
