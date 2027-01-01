module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Radius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The growing chain remains below the current radius until the last application. -/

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
namespace Setup

variable (h : Setup M K t α ρ n U g O) (z : Anchor U) {m : ℕ}
include h

theorem span {r : ℝ} (hr : ρ.val/4 ≤ r)
    (ha : ∀ k, m = k+1 → M.guard*(α.val*F.ratio.val^k) ≤ r) :
    Reaches M U (grow U z α m g) r := by
  cases m with
  | zero => exact h.old.mono hr
  | succ k =>
    intro i
    change Fin (g.word.1+1) at i
    cases i using Fin.cases with
    | zero =>
      rw [Arm.head,Arm.last,dist_self,zero_add]
      exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
        (mul_pos α.property (pow_pos F.ratio.property k)).le z.upper)
        (zero_le_one.trans M.guard_pos)).trans (ha k rfl)
    | succ i =>
      rw [Arm.next_point,Arm.next_final]
      exact (h.old i).trans hr

theorem inner (hm : m ≤ n) :
    Reaches M U (grow U z α m g) (ρ.val/4) := by
  refine h.span z le_rfl ?_
  rintro k rfl
  have ht := h.before hm
  rw [pow_succ] at ht
  linarith only [ht,ρ.property.le,mul_le_mul_of_nonneg_right h.ratio
    (mul_pos α.property (pow_pos F.ratio.property k)).le]

theorem vicinity (hm : m ≤ n+1) :
    Reaches M U (grow U z α m g) (M.guard*ρ.val) := by
  refine h.span z (by linarith only [le_mul_of_one_le_left ρ.property.le M.guard_pos,
    ρ.property.le]) ?_
  rintro k rfl
  exact mul_le_mul_of_nonneg_left (h.before (Nat.le_of_succ_le_succ hm))
    (zero_le_one.trans M.guard_pos)

theorem packed (hm : m ≤ n+1) : Packed M (grow U z α m g) := by
  have hs := (h.vicinity z hm).small h.tiny
  refine ⟨Arm.protect z m h.prior.safety (h.hole z),?_,hs⟩
  cases m with
  | zero => exact h.prior.internal
  | succ m =>
    have hl := hs (0 : Fin (g.word.1+1))
    rw [Arm.last] at hl
    exact Arm.inside z h.prior.internal hl

theorem detached (hf : Reaches M U f (8*M.guard*ρ.val)) : Separated M f O := by
  intro i j
  have hd := dist_triangle (O.point j) (f.point i) U
  rw [dist_comm (O.point j) (f.point i)] at hd
  linarith only [hf i,h.far j,hd]

theorem exterior (hm : m ≤ n+1) : Separated M (grow U z α m g) O := by
  apply h.detached
  exact (h.vicinity z hm).mono (by linarith only [mul_pos (one_pos.trans_le M.guard_pos) ρ.property])

end Setup
end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch
end
