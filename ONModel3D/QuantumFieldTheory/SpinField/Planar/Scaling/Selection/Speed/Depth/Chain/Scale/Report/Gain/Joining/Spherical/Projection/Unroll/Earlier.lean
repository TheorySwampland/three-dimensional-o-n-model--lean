module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Pitch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Identify the scale counted from the parent with the same
pitch counted from the child. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Unroll

open Network Network.Flow
open Critical (Spacing)
open Mixed (Graph)
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell)
open Letter.Period.Magnetic (N)

variable {κ : Type} {F : Frame κ} {M : Model F} {K τ : ℝ}
    {t : Spacing} {n b m : ℕ} {v : Atlas.Space}
    (h : Patch.Link M K τ t n b m)

local notation "B" => F.ratio.val
local notation "δ" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

include h in
theorem positive (i : ℕ) : 0 < level F n b i := mul_pos (pow_pos F.ratio.property _) (base_pos h)

theorem unitAt {i : ℕ} (hi : i ≤ m+1) :
    Patch.UnitAt F K (level F n b i) (pitch h i) :=
  ⟨positive h i,rfl,tuned h i,short h hi⟩

theorem step_size (i : ℕ) : (pitch h (i+1)).val/(K*B) = level F n b i := by
  rw [old]
  change (K*level F n b i)*B/(K*B) = _
  have hK := h.geometry.pos
  have hB : 0 < B := F.ratio.property
  field_simp

include h in
theorem earlier_level {i j : ℕ} (hij : i+j=m) :
    Patch.subscale F σ j = level F n b i := by
  have hB : 0 < B := F.ratio.property
  unfold Patch.subscale level
  rw [div_eq_iff (pow_pos hB (j+1)).ne',← Patch.Mesh.depth h.steps h.pos]
  rw [mul_right_comm,← pow_add,← Nat.add_assoc,hij]

theorem earlier {i j : ℕ} (hij : i+j=m) :
    Patch.earlier F (h.scale.pitch h.geometry) j = pitch h i := by
  apply Subtype.ext
  rw [(Patch.start j (h.scale.unit h.geometry)).eq,earlier_level h hij]
  rfl

theorem start {i j : ℕ} (hij : i+j=m) :
    Arm.firstRadius F (Patch.subscale F σ j)
      K (Patch.subscale_pos F (h.scale.unit h.geometry).scale j) h.geometry.pos =
      pitch h (i+1) := by
  apply Subtype.ext
  change K*Patch.subscale F σ j*B = _
  rw [earlier_level h hij,old]
  rfl

theorem stage : Arm.firstRadius F δ K (base_pos h) h.geometry.pos = pitch h 1 := by
  apply Subtype.ext
  change K*δ*B = K*(B^1*δ)
  ring

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
