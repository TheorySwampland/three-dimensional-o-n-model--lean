module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Grid
import Mathlib.Tactic.Positivity

/-! Every intermediate outer reading is taken at the original
cell center, before moving the final output to the parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {s : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Arm

variable {v w : Space} {a : Spacing} {g : Graph}

variable {M : Model F} {K τ : ℝ} {u : I → Space} {x : I}

def level (F : Frame κ) (s : ℝ) (j : ℕ) := F.ratio.val^(j+1)*s

structure Rod (M : Model F) (K s : ℝ) (n : ℕ) : Prop where
  place : Geometry M K
  pos : 0 < s
  small : M.radius * (F.ratio.val^n*s) ≤ 1
  lattice : ∃ j : ℤ, K*s = F.period^j

namespace Rod

variable (h : Rod M K s n) (p : Anchor (u x))

include h in
theorem positive (i : Fin n) : 0 < level F s i.val :=
  mul_pos (pow_pos F.ratio.property _) h.pos

include h in
theorem short (i : Fin n) : M.radius * level F s i.val ≤ 1 :=
  (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ F.ratio_ge i.isLt) h.pos.le)
      M.radius_pos.le).trans h.small

def stage (i : Fin n) :
    Step M (u x) (u x) s (level F s i.val) (firstRadius F s K h.pos h.place.pos) i.val :=
  physical h.place p h.pos rfl (h.short i)
    (by rw [dist_self]; exact mul_nonneg two_pos.le (h.positive i).le) h.lattice

variable (c : Conditions M τ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (row : ∀ i : Fin n, M.support u (level F s i.val) {x} →L[ℝ] V)

def input (i : Fin n) : N Graph →L[ℝ] V :=
  (row i).comp (applyTo c (u := u) (q := u) (x := x) (y := x) (stage h p i))

def stream : N Graph →L[ℝ] Slot.Line V :=
  readings (input h p c row)

theorem charge {C : ℝ} (hc : 0 ≤ C) (hr : ∀ i, ‖row i‖ ≤ C) :
    ‖stream h p c row‖ ≤ C * ∑' j, budget M τ j := by
  refine (readings_bound _).trans ?_
  refine le_trans (b := ∑ i : Fin n, C*budget M τ i.val) (sum_le_sum fun i _ => ?_) ?_
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hr i) (apply_bound ..) (norm_nonneg _) hc)
  rw [← mul_sum,Fin.sum_univ_eq_sum_range (budget M τ)]
  exact mul_le_mul_of_nonneg_left
    ((series M τ).sum_le_tsum _ fun j _ => (budget_pos M c.pos j).le) hc

theorem past (z : N Graph) (j : ℤ) (hj : j ≤ 0) : stream h p c row z j = 0 :=
  readings_before _ _ _ hj

theorem at_label (z : M.Label u s {x}) (i : Fin n) :
    stream h p c row (M.raw s z.val) ((i.val:ℤ)+1) =
      τ^(i.val+1) • row i (M.atom (target (q := u) (y := x) (stage h p i) z)) := by
  rw [stream,readings_at,input,ContinuousLinearMap.comp_apply,apply_raw c _ z,map_smul]

end Rod

end Arm


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
