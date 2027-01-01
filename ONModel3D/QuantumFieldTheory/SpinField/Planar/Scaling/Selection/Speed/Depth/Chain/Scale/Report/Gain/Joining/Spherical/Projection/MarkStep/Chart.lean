module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Factor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Elect a chart once for the grown packet and keep it open for all its predecessors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch

open Finset Network Network.Flow Network.Flow.Mark
open Critical (Spacing)
open Mixed (Graph)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {g f O : Graph}
    {U w : Atlas.Space} {t ρ α : Spacing} {K : ℝ} {n : ℕ}

namespace Cut


open Arm (grow Anchor)

structure Available (M : Model F) (U w : Atlas.Space) (z : Anchor U)
    (α ρ : Spacing) (n : ℕ) (g O : Graph) : Prop where
  unit : ‖w‖ = 1
  outside : OpenAt M w O
  outermost : OpenAt M w (grow U z α (n+1) g)
  room : 5*ρ.val ≤ dist U (-w)

namespace Setup

variable (h : Setup M K t α ρ n U g O) (z : Anchor U)
include h

theorem chart : ∃ w, Available M U w z α ρ n g O := by
  have hg := (h.packed z (le_refl (n+1))).union h.remote (h.exterior z le_rfl)
  have he := hg.safety.chosen_clear (by linarith only [h.large]) F.ratio_ge hg.small
  obtain ⟨hl,hr⟩ := unpack (M := M) he
  refine ⟨_,Graph.chosen_norm ..,hr,hl,?_⟩
  have hh := hl (0 : Fin (g.word.1+1))
  rw [Arm.last,Arm.head,← h.scale] at hh
  have hu : 1/2 ≤ z.factor := z.half
  have hs := mul_le_mul_of_nonneg_right h.large ρ.property.le
  linarith only [hh,hs,ρ.property.le,mul_le_mul_of_nonneg_right hu
    (mul_pos (one_pos.trans_le M.guard_pos) ρ.property).le]

variable {z} (a : Available M U w z α ρ n g O)
include a

theorem clear {m : ℕ} (hm : m ≤ n+1) : OpenAt M w (grow U z α m g) := by
  rcases hm.eq_or_lt with rfl|hm
  · exact a.outermost
  exact (h.inner z (Nat.le_of_lt_succ hm)).openAt (by linarith only [a.room,ρ.property.le])

theorem original_clear : OpenAt M w g :=
  h.old.openAt (by linarith only [a.room,ρ.property.le])

end Setup
end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch
end
