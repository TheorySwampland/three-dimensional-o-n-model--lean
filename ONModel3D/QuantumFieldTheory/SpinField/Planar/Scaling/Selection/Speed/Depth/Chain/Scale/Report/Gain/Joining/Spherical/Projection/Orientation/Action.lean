module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Resolver

/-! Assemble a reflection action on the very same system used for
the weighted estimates. Its low representation is only a cell
permutation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

open Atlas
open QFTInfra.Foundation (Point)

namespace Orientation

open Tower

variable {n b m : ℕ} {W E Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k K M D C c κ μ a τ γ σ : ℝ}

open QFTInfra.Foundation (Point)

variable {q : W →L[ℝ] E} {s j : E →L[ℝ] W} {T : Point 2 → W →L[ℝ] W}
    {e : ℝ}


variable {r : ∀ n, Sheet W k n} {A : ∀ n, (r (n*b)).V →L[ℝ] (r n).V}
    {t : Path b m c a τ} {z : Z → Space}

variable {G : Projected r t K E Z}

structure Reflected (r : ∀ n, Sheet W k n) (A : ∀ n, (r (n*b)).V →L[ℝ] (r n).V)
    (t : Path b m c a τ) where
  turn : ∀ i, Canvas.Reversal (r (t.n i)).c (r (t.n i)).G Cell.mirror
  port : ∀ i, (turn i).Compatible (r (t.n i)).u
  natural : ∀ (i : Fin m) v, Guide.step r A (t.next i) ((turn i.castSucc).isometry v) =
    (turn i.succ).isometry (Guide.step r A (t.next i) v)

namespace Reflected

variable (h : Reflected r A t) (v : Verifies r A t z G σ e q s j)

def action (h : Reflected r A t) (v : Verifies r A t z G σ e q s j) (ρ : Z → Z)
    (hr : ∀ i, z (ρ i) = flip (z i))
    (hw : ∀ i l, G.P l i = (r (t.n i)).c.change (r (t.n i)).G (G.r l i)) :
    G.Action where
  low i := low (t.n i) E
  high i := (h.turn i).isometry
  move := ρ
  twice _ := Orientation.twice _ _
  read i x := by
    rw [v.read,v.read]
    exact funext fun y => congrArg q ((h.port i).read x y)
  insert i x := by
    rw [v.insert,v.insert]
    exact ((h.port i).write (fun y => s (x y))).symm
  layer i x := by rw [v.transfer]; exact h.natural i x
  spatial l i x := by
    rw [System.W,System.W,v.weights,v.weights,hr]
    exact low_weight τ a (z l) x
  field l i x := by
    rw [hw,hw,v.weights,v.weights,hr]
    exact (h.turn i).change_apply (rate_eq _ _ _ _) _

include h v in
theorem inlet (x : Cell (t.n 0) → E) :
    (h.turn 0).isometry (G.J x) = G.J (low (t.n 0) E x) := by
  rw [v.initial,v.initial]
  exact (h.port 0).write (fun y => j (x y))

end Reflected

end Orientation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
