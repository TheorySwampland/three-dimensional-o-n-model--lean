module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Inside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All final physical representatives lie in a smaller cap about the
child, before moving the registration to its parent. This leaves room
for the unchanged exterior measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Unroll

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Critical (Spacing)
open Mixed (Graph)
open Atlas (Cell Space)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {K τ : ℝ}
    {t : Spacing} {n b m : ℕ} {v : Space} {g : Graph}
    (h : Patch.Link M K τ t n b m)

local notation "B" => F.ratio.val
local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

abbrev Tight (M : Model F) (n : ℕ) (v : Space) (g : Graph) :=
  M.Valid (fun _ : Unit => v) ((1/(n:ℝ))/2) {()} g

include h in
theorem half_level {i : ℕ} (hi : i ≤ m) : level F n b i ≤ σ/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  refine (mul_le_mul_of_nonneg_right h.geometry.long (positive h i).le).trans ?_
  rw [level,← mul_assoc,← pow_succ']
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ F.ratio_ge (Nat.succ_le_succ hi))
    (base_pos h).le).trans_eq (Patch.Mesh.depth h.steps h.pos)

theorem half_pitch : M.guard*(pitch h m).val ≤ M.radius*(σ/2) := by
  apply le_of_mul_le_mul_right _ (show 0 < B from F.ratio.property)
  rw [mul_assoc,← old,total]
  have hs : 0 ≤ σ := by positivity
  linarith only [mul_le_mul_of_nonneg_right h.geometry.fit hs]

theorem tight (z : Anchor v) {i j : ℕ} (hg : Inside h v i g) (he : i+j=m) :
    Tight M n v (current h z i j g) := by
  have hv := current_valid h z hg he.le
  have hx (k : Fin g.word.1) :
      dist (g.point k) v + M.guard*g.finalScale B k ≤ M.radius*(σ/2) :=
    (Arm.old hg.1 k).trans (mul_le_mul_of_nonneg_left
      (half_level h (show i ≤ m by omega)) M.radius_pos.le)
  refine ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,fun k => ⟨(),Finset.mem_singleton_self _,?_⟩⟩
  unfold current
  cases j with
  | zero => exact hx k
  | succ j =>
    change Fin (g.word.1+1) at k
    cases k using Fin.cases with
    | zero =>
      rw [Arm.head,Arm.last,dist_self,zero_add,← progress,show i+1+j=m by omega]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (pitch h m).property.le z.upper)
        (zero_le_one.trans M.guard_pos)).trans (half_pitch h)
    | succ k =>
      rw [Arm.next_point,Arm.next_final]
      exact hx k

include h in
theorem tight_parent {x : Cell (n*b)} (hg : Tight M n x.center g) :
    M.Valid Cell.center σ {Cell.parent h.pos x} g := by
  refine Model.recenter hg fun _ _ => ⟨_,Finset.mem_singleton_self _,?_⟩
  have hs : 0 ≤ σ := by positivity
  linarith only [h.close x,mul_le_mul_of_nonneg_right h.geometry.large hs]

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
