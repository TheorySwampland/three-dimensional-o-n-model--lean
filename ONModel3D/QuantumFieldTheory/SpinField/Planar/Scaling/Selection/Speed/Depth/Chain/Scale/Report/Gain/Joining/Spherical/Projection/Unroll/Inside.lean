module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.View
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every prefix of the original arm, and each template arm,
is still a valid singleton at the measurement radius. -/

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
theorem level_bound {i : ℕ} (hi : i ≤ m+1) : M.radius*level F n b i ≤ 1 := by
  have he : level F n b i ≤ σ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ F.ratio_ge hi)
      (base_pos h).le).trans_eq (Patch.Mesh.depth h.steps h.pos)
  exact (mul_le_mul_of_nonneg_left he M.radius_pos.le).trans h.scale.radius

theorem first (i : ℕ) : Arm.firstRadius F (level F n b i) K (positive h i) h.geometry.pos =
    pitch h (i+1) := by
  apply Subtype.ext
  rw [old]
  rfl

theorem combine (F : Frame κ) (n b i j : ℕ) : level F n b (i+j+1) = F.ratio.val^(j+1)*level F n b i := by
  unfold level
  rw [show i+j+1 = j+1+i by omega,pow_add,mul_assoc]

variable {i j : ℕ} {g : Graph}

theorem current_valid (z : Anchor v) (hg : Inside h v i g) (hj : i+j ≤ m) :
    M.Valid (fun _ : Unit => v) (level F n b (i+j+1)) {()} (current h z i j g) := by
  have hp := positive h (i+j+1)
  let hi := Arm.physical h.geometry z (positive h i) (combine F n b i j)
    (level_bound h (Nat.succ_le_succ hj)) (v := v)
    (by rw [dist_self]; exact mul_nonneg two_pos.le hp.le) (tuned h i)
  let y : M.Label (fun _ : Unit => v) (level F n b i) {()} := ⟨g,hg.1⟩
  have he := (Arm.target (u := fun _ : Unit => v) (x := ()) (q := fun _ : Unit => v)
    (y := ()) hi y).property
  change M.Valid _ _ _ (Arm.grow v z (Arm.firstRadius F (level F n b i) K
    (positive h i) h.geometry.pos) j g) at he
  rw [first h i] at he
  exact he

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
