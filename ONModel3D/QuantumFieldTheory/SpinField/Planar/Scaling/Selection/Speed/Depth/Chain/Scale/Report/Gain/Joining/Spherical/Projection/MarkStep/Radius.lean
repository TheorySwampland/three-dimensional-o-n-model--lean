module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Target
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The inherited patch fits strictly inside the hole of every enclosing chain. -/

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


def Reaches (M : Model F) (U : Atlas.Space) (g : Graph) (r : ℝ) :=
  ∀ i, dist (g.point i) U + M.guard*g.finalScale F.ratio.val i ≤ r

theorem Reaches.small {r : ℝ} (h : Reaches M U g r) (hr : r ≤ 1) (i) :
    M.guard*g.finalScale F.ratio.val i ≤ 1 :=
  (le_add_of_nonneg_left dist_nonneg).trans ((h i).trans hr)

theorem Reaches.openAt {r : ℝ} (h : Reaches M U g r) (hr : r ≤ dist U (-w)) :
    OpenAt M w g := by
  intro i
  linarith only [h i,hr,dist_triangle_left U (-w) (g.point i),
    mul_pos (one_pos.trans_le M.guard_pos) (Graph.final_pos (g := g) F.ratio_ge i)]

theorem Reaches.mono {r s : ℝ} (h : Reaches M U g r) (hr : r ≤ s) : Reaches M U g s :=
  fun i => (h i).trans hr

open Arm (grow Anchor)
namespace Setup

variable (h : Setup M K t α ρ n U g O) (z : Anchor U) {m : ℕ}
include h

theorem large : 32 ≤ M.guard := by
  linarith only [guard h.ready.fit M,h.ready.fit.protect]

theorem ratio : 8*M.guard ≤ F.ratio.val := by
  have he := h.geometry.fit
  rw [h.eq] at he
  exact le_of_mul_le_mul_left (by linarith only [he]) M.radius_pos

theorem base : Reaches M U g (α.val/(4*F.ratio.val)) := by
  intro i
  refine (Arm.old h.original i).trans (le_of_eq ?_)
  rw [h.eq]
  have hp := M.radius_pos
  have hr := F.ratio.property
  field_simp

theorem hole (i) :
    dist (g.point i) U + M.guard*g.finalScale F.ratio.val i < z.factor*(α.val/M.guard) := by
  refine (h.base i).trans_lt ?_
  have hD := one_pos.trans_le M.guard_pos
  have hr := F.ratio.property
  have hu : 1/2 ≤ z.factor := z.half
  rw [← mul_div_assoc,div_lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 4) hr) hD]
  linarith only [mul_le_mul_of_nonneg_right h.ratio α.property.le,
    mul_le_mul_of_nonneg_right hu (mul_pos α.property hr).le,mul_pos hD α.property]

theorem before (hm : m ≤ n) : α.val*F.ratio.val^m ≤ ρ.val := by
  rw [h.scale]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ F.ratio_ge hm) α.property.le

theorem old : Reaches M U g (ρ.val/4) := by
  have ha := h.before (Nat.zero_le _)
  rw [pow_zero,mul_one] at ha
  refine h.base.mono ?_
  rw [div_le_iff₀ (mul_pos (by norm_num) F.ratio.property)]
  linarith only [ha,le_mul_of_one_le_right ρ.property.le F.ratio_ge]

theorem prior : Packed M g :=
  ⟨h.original.2.1,h.original.2.2.1,h.old.small (by linarith only [h.short])⟩

end Setup
end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch
end
