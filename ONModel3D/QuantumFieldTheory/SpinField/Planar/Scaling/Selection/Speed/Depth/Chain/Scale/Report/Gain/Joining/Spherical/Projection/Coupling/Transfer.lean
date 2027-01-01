module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Tensor

/-! Agreement of tested normal measures passes to linear maps whose
pullbacks are again bounded measurable tests. It therefore suffices to
verify the transferred identity on fitted pairs of labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Finset Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell Space)
open MarkStep.Top (Bonds)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F}
    {δ K u s τ : ℝ} {ρ t : Spacing} {w y : Flow.Family} {n m b : ℕ}

open Footprint (realize)
open Calibration.High
open Network.Flow.Slot (Mass Local)

variable {a : ℝ} {η : Wide} {i : Cell n} {x x' : Mass F' u} {z z' : N Graph}

local notation "σ" => (1/(n:ℝ))

open Letter.Period.Magnetic.Initial (Tested)

namespace Paired

theorem test (h : Paired M a δ η i ρ x z)
    {f : Mass F' u → ℝ} {g : N Graph → ℝ} (hf : Tested f) (hg : Tested g)
    (he : ∀ (w : Local F' u) (y : Flow.Family), Fits M i ρ w y →
      f (Calibration.High.atom a η w) = g (ratio δ w.val y • M.raw σ (realize (Anchor.cell i) ρ y))) :
    f x = g z := by
  obtain ⟨L,hL⟩ := hf
  obtain ⟨R,hR⟩ := hg
  rw [hL,hR]
  refine h L R fun w y hw => ?_
  rw [← hL,← hR]
  exact he w y hw

theorem transfer {j : Cell m} {r : Spacing}
    (A : Mass F' u →L[ℝ] Mass F' u) (B : N Graph →L[ℝ] N Graph)
    (h : Paired M a δ η i ρ x z)
    (ha : ∀ L : Table.Map (Local F' u), Tested (fun v => N.eval _ (A v) L))
    (hb : ∀ R : Table.Map Graph, Tested (fun v => N.eval _ (B v) R))
    (he : ∀ (w : Local F' u) (y : Flow.Family), Fits M i ρ w y →
      Paired M a δ η j r (A (Calibration.High.atom a η w))
        (B (ratio δ w.val y • M.raw σ (realize (Anchor.cell i) ρ y)))) :
    Paired M a δ η j r (A x) (B z) := by
  intro L R hL
  exact h.test (ha L) (hb R) fun w y hw => he w y hw L R hL

end Paired

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
