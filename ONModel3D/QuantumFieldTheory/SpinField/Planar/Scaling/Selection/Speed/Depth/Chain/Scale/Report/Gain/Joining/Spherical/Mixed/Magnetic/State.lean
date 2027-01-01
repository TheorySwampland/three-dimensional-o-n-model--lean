module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Independent
import Mathlib.Tactic.Linarith

/-! The whole marked state can be transported before it is
contracted with a second graph. Each chart change takes place
on the subspace whose letters avoid the destination pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Graph

open Finset Network Network.Flow Network.Flow.Mark
open Magnetic
open Speed.Depth.Radial.Magnetic.Word
open scoped Classical

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (g : Graph) (z : Atlas.Space) (b : Book κ) (L : Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) (F : Frame κ)

def indexed (P : Fin g.word.1 → ℕ) : Space J :=
  let a := labels b F.ratio (draw P g.word.2) (draw P (g.place z).2)
    (fun i => g.pole (pick (chained P) i)) z
  Source.value L (token J ∘ a) (Book.key D)
    ((b.scheme (form P)).program F.protect F.ratio.val (draw P (g.place z).2))

theorem state_indexed :
    g.state z b L D F = g.indexed z b L D F (kinds g.word) := by
  change g.indexed z b L D F (kinds (g.place z)) = _
  rw [g.same_kinds]

variable {g z F L} {d : ℝ} {w : Atlas.Space}

local notation "R" => F.ratio.val
local notation "P₀" => kinds g.word

set_option maxHeartbeats 1300000 in
theorem carries_state (hf : Fit F) (hp : g.Protected d R)
    (hd : 16*(F.protect*F.period) ≤ d) (hi : g.Internal d R)
    (hz : ‖z‖ = 1) (ht : g.Clearance (d/2) R z)
    (hw : ‖w‖ = 1) (hc : g.Clearance (d/2) R w)
    (he : Compatible L (induced L z w) z w) :
    Carries z w (g.state z b L D F) (g.state w b L D F) := by
  have hl := (span hf hd).1
  have hh : 32 ≤ d := by linarith only [hl,Book.bound hf]
  have ho := hp.schedule hc ht hl hf.one F.ratio_ge hw hz
  rw [state_indexed,state_indexed]
  exact carry_program b D F hz he
    (v := fun i => g.pole (pick (chained (P₀)) i))
    (a := draw (P₀) g.word.2)
    (fun _ => g.unit _) (placed_leg hz ht hc hi hh F.ratio_ge)
    (placed_wall ht hi hh F.ratio_ge) (placed_wall hc hi hh F.ratio_ge) ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Graph
end
