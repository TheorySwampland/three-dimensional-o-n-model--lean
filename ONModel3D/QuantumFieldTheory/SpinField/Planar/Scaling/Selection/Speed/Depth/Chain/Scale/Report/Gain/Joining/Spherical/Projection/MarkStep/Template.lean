module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Chart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Place each template in the common chart with the appropriate side of the cut. -/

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

variable {d : Flow.Pattern}

theorem limit : 5*ρ.val ≤ 1 := by
  linarith only [mul_le_mul_of_nonneg_right h.large ρ.property.le,h.tiny,ρ.property.le]

theorem range (hd : ∀ i, radius (d.point i) ≤ 4) :
    Reaches M U (image z ρ t d) (5*ρ.val) := by
  intro i
  change Fin d.size at i
  have he : dist ((image z ρ t d).point i) U ≤ ρ.val*radius (d.point i) :=
    close z ρ (d.point i)
  linarith only [he,mul_le_mul_of_nonneg_left (hd i) ρ.property.le,
    size z h.ready.tiny F.ratio.val ρ d i,ρ.property.le]

theorem pattern (hd : ∀ i, radius (d.point i) ≤ 4) (hc : d.Clear F.protect F.ends.unit) :
    Packed M (image z ρ t d) :=
  ⟨separate z h.ready.tiny h.short hd hc,inside z h.ready.tiny h.short hd,
    (h.range z hd).small h.limit⟩

theorem remote_pattern (hd : ∀ i, radius (d.point i) ≤ 4) :
    Separated M (image z ρ t d) O :=
  h.detached ((h.range z hd).mono (by
    linarith only [le_mul_of_one_le_left ρ.property.le M.guard_pos,ρ.property.le]))

theorem local_pattern (hd : ∀ i, 2 < radius (d.point i) ∧ radius (d.point i) < 4) :
    Separated M (grow U z α n g) (image z ρ t d) := by
  intro i j
  change Fin d.size at j
  have hv : ρ.val/2 < dist ((image z ρ t d).point j) U :=
    away z h.short (hd j).2.le (hd j).1
  have he := dist_triangle ((image z ρ t d).point j) ((grow U z α n g).point i) U
  rw [dist_comm _ ((grow U z α n g).point i)] at he
  linarith only [hv,he,h.inner z le_rfl i,size z h.ready.tiny F.ratio.val ρ d j,ρ.property.le]

end Setup
end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch
end
