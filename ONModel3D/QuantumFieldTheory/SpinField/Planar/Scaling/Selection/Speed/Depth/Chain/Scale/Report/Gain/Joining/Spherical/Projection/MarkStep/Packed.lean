module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Pool
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Legal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A protected patch and a remote measurement share a safe chart
as soon as their guarded regions are disjoint. -/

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



structure Packed (M : Model F) (g : Graph) : Prop where
  safety : g.Protected M.guard F.ratio.val
  internal : g.Internal M.guard F.ratio.val
  small : ∀ i, M.guard * g.finalScale F.ratio.val i ≤ 1

abbrev OpenAt (M : Model F) (w : Atlas.Space) (g : Graph) :=
  g.Clearance (M.guard/2) F.ratio.val w

theorem guard (hf : Fit F) (M : Model F) : 16*F.protect ≤ M.guard :=
  (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hf.pos.le F.period_gt.le)
    (by norm_num : (0:ℝ) ≤ 16)).trans M.spacing

theorem legal (hf : Fit F) (hg : Packed M g) (hw : ‖w‖ = 1) (hc : OpenAt M w g) :
    Legal F.protect F.ratio.val (g.place w).2 :=
  hg.safety.legal hc (guard hf M) hf.one F.ratio_ge hw

theorem Packed.union (hg : Packed M g) (hh : Packed M f)
    (hs : Separated M g f) : Packed M (Patch.union g f) := by
  have he (j) : Packed M (pair g f j) := by cases j; exact hg; exact hh
  constructor
  · intro i l hil
    obtain ⟨⟨j,i⟩,rfl⟩ := (position (pair g f)).surjective i
    obtain ⟨⟨k,l⟩,rfl⟩ := (position (pair g f)).surjective l
    by_cases he : j = k
    · subst k
      simp only [Patch.union,Graph.Separate,Graph.Enclosed,pool_point,pool_final,pool_hole]
      exact (he j).safety (show i ≠ l by intro h'; subst l; exact hil rfl)
    left
    simp only [Patch.union,Graph.Separate,pool_point,pool_final]
    cases j <;> cases k
    · exact (he rfl).elim
    · exact hs i l
    · rw [add_comm,dist_comm]
      exact hs l i
    exact (he rfl).elim
  · intro i
    obtain ⟨⟨j,i⟩,rfl⟩ := (position (pair g f)).surjective i
    simp only [Patch.union,pool_point,pool_final,pool_pole]
    exact (he j).internal i
  intro i
  obtain ⟨⟨j,i⟩,rfl⟩ := (position (pair g f)).surjective i
  simp only [Patch.union,pool_final]
  exact (he j).small i

theorem combine (hg : OpenAt M w g) (hh : OpenAt M w f) :
    OpenAt M w (union g f) := by
  intro i
  obtain ⟨⟨j,i⟩,rfl⟩ := (position (pair g f)).surjective i
  simp only [union,pool_point,pool_final]
  cases j
  · exact hg i
  exact hh i

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch
end
