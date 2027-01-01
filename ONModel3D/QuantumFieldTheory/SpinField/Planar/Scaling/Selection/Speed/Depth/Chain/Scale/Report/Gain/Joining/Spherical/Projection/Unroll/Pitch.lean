module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Target
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Use one absolute sequence of pitches for the old graph
and for all new emissions. The last term is the pitch of
the parent cell. -/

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

def level (F : Frame κ) (n b j : ℕ) := F.ratio.val^j*(1/((n*b:ℕ):ℝ))

include h in
theorem base_pos : 0 < δ := by
  have := h.scale.pos
  have := h.pos
  positivity

def pitch (j : ℕ) : Spacing :=
  ⟨K*level F n b j,
    mul_pos h.geometry.pos (mul_pos (pow_pos F.ratio.property _) (base_pos h))⟩

theorem total : (pitch h (m+1)).val = K*σ := by
  change K*(B^(m+1)*δ) = _
  rw [Patch.Mesh.depth h.steps h.pos]

theorem pitch_mono : Monotone (fun i => (pitch h i).val) :=
  fun _ _ hij => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ F.ratio_ge hij) (base_pos h).le) h.geometry.pos.le

theorem old (j : ℕ) : (pitch h (j+1)).val = (pitch h j).val*B := by
  change K*(B^(j+1)*δ) = K*(B^j*δ)*B
  rw [pow_succ]
  ring

theorem progress (i j : ℕ) : (pitch h (i+j)).val = (pitch h i).val*B^j := by
  change K*(B^(i+j)*δ) = K*(B^i*δ)*B^j
  rw [pow_add]
  ring

theorem short {i : ℕ} (hi : i ≤ m+1) : (pitch h i).val ≤ 1/4 :=
  (pitch_mono h hi).trans ((total h).le.trans h.scale.short)

theorem guard {i : ℕ} (hi : i ≤ m+1) : M.guard*(pitch h i).val ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left ((pitch_mono h hi).trans (total h).le)
    (zero_le_one.trans M.guard_pos)).trans ?_
  rw [h.size]
  linarith only [h.scale.cap]

theorem tuned (i : ℕ) : ∃ j : ℤ, (pitch h i).val = F.period^j := by
  obtain ⟨j,hj⟩ := Arm.down h.scale.lattice h.steps
  refine ⟨j+((F.long*i:ℕ):ℤ),?_⟩
  rw [zpow_add₀ F.period_pos.ne',zpow_natCast,← hj,pow_mul]
  change K*(B^i*δ) = K*δ*B^i
  ring

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
