module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Chart

/-! Read the packet recursively with the original native tags at every radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch

open Finset Network Network.Flow Network.Flow.Mark
open Critical (Spacing)
open Mixed (Graph)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {M : Model F} {g f O : Graph}
    {U w : Atlas.Space} {t ρ α : Spacing} {K : ℝ} {n : ℕ}

namespace Cut

variable (b : Book κ) (L : Mark.Space ℝ →ₗ[ℝ] ℝ)
    (D : Module.End ℝ (κ → ℝ))

open Arm (grow Anchor)
namespace Setup

variable (h : Setup M K t α ρ n U g O) {z : Anchor U} (a : Available M U w z α ρ n g O)
include h a

theorem packet {m : ℕ} (hm : m ≤ n+1) :
    (grow U z α m g).state w b L D F =
      Mixed.chain b L D F.ratio w z.pole (z.center,α) (g.state w b L D F) m := by
  cases m with
  | zero => rfl
  | succ m =>
    have hc := h.clear a hm
    have hf := h.ready.fit
    refine surround b L D z hf (legal hf h.prior a.unit (h.original_clear a))
      (legal hf (h.packed z hm) a.unit hc) ?_
    intro i
    change Fin g.word.1 at i
    have hi : (grow U z α (m+1) g).Enclosed M.guard F.ratio.val i.succ
        (0 : Fin (g.word.1+1)) := by
      rw [Graph.Enclosed,Arm.head,Arm.hole,Arm.next_point,Arm.next_final]
      exact h.hole z i
    exact hi.place hc (guard hf M) hf.one F.ratio_ge a.unit

theorem project :
    (grow U z α (n+1) g).state w b L D F = Mixed.project b L D w z.pole (z.center,ρ)
      ((grow U z α n g).state w b L D F) := by
  have he : Book.sphere F.ratio (z.center,α) n = (z.center,ρ) :=
    Prod.ext rfl (Subtype.ext h.scale.symm)
  rw [packet b L D h a le_rfl,packet b L D h a (Nat.le_succ n),Mixed.chain,he]

end Setup
end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch
end
