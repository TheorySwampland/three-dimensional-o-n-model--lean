module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Column

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A single outer readout covers the face template and the entire
mixed arm. The increase in cutoff is fixed and independent of
the number of labels or marked spheres. -/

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
    {s r : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Patch

variable {v w : Space} {a : Spacing} {g : Graph}

open Arm (Anchor)
variable {M : Model F} {K C δ : ℝ} {t ρ : Spacing}


variable {u : I → Space} {x : I}
    (h : Ready M K t) (hk : K = 4*M.radius) (e : UnitAt F K s ρ) (z : Anchor (u x))
    (i : Fin F.ends.count) (y : M.Label u s {x})

local notation "D" => F.ends.outer i
local notation "A" => image z ρ t (D)

def joint (ρ t : Spacing) (z : Anchor (u x)) (i : Fin F.ends.count) (y : M.Label u s {x}) :=
  union y.val (image z ρ t (F.ends.outer i))

include h hk e in
theorem joint_valid :
    M.Valid u (32*s) {x} (joint ρ t z i y) := by
  have hu : M.Valid u (32*s) {x} y.val := by
    refine Model.recenter y.property fun j hj => ⟨j,hj,?_⟩
    rw [dist_self,zero_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [e.scale]) M.radius_pos.le
  exact union_valid hu (h.outer e z i)
    (outside z h.tiny e.short (by rw [e.eq,hk]) (h.fit.high i) y.property)

include h e in
theorem outer_cost :
    M.price (32*s) (A) ≤ cost M t (K/32) (D) :=
  bound z (div_pos h.pos (by norm_num)) (mul_pos (by norm_num) e.scale)
    (by rw [e.eq]; ring) e.short (fun j => (h.fit.high i j).2.le) (h.outer e z i)

include z in
theorem inner_cost (hs : 0 < s) :
    M.price (32*s) y.val ≤ (32:ℝ)^M.exponent * M.price s y.val := by
  have hh (j) : dist (y.val.point j) (u x) ≤ M.radius*s := by
    obtain ⟨i,hi,hj⟩ := M.location y j
    rwa [mem_singleton.mp hi] at hj
  have he := Arm.cap z.unit hh M.radius_pos.le hs (show s ≤ 32*s by linarith)
  rw [mul_div_cancel_right₀ _ hs.ne'] at he
  have hi := mul_le_mul_of_nonneg_left he (mul_pos M.loss_pos (gapRate_pos F.ratio.val)).le
  rw [Model.price,Model.price,mul_left_comm ((32:ℝ)^M.exponent) _ (exp _),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 32),← Real.exp_add]
  have ht := M.cost_pos
  have hu := M.mark_pos
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  unfold Model.extent Model.exponent
  linarith only [hi]

def payment (M : Model F) (t : Spacing) (K : ℝ) (i : Fin F.ends.count) :=
  (32:ℝ)^M.exponent * cost M t (K/32) (F.ends.outer i)

theorem payment_pos : 0 < payment M t K i :=
  mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (cost_pos ..)

include h e in
theorem joint_price :
    M.price (32*s) (joint ρ t z i y) ≤ payment M t K i * M.price s y.val := by
  refine (union_cost M (32*s) y.val (A)).trans
    ((mul_le_mul (inner_cost z y e.scale) (outer_cost h e z i)
      (M.price_pos _ _).le (by have := M.price_pos s y.val; positivity)).trans_eq ?_)
  exact mul_right_comm ..

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
