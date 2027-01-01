module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Send
import Mathlib.Tactic.Positivity

/-! Uniform summability of the physical re-emission maps, including
the explicit price of the magnetic unit correction. -/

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


variable [Fintype κ] {u : I → Space} {q : J → Space} {x : I} {y : J}
    {τ : ℝ} (h : Ready M K t) (e : UnitAt F K r ρ) (p : Anchor (u x))
    (d : Arm.Geometry M K) (c : Arm.Conditions M τ)
    (hr : M.radius*r ≤ 1) (hd : dist (u x) (q y) ≤ 2*r)
    (f : Fin F.ends.count → ℝ)

def allowance (M : Model F) (τ : ℝ) (t : Spacing) (K C : ℝ) :=
  (∑' j, Arm.budget M τ j) * columnCost M t K C

theorem sum_le (hc : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C) (n : ℕ) :
    ∑ j ∈ range n, ‖write h e p d c hr hd f j‖ ≤ allowance M τ t K C := by
  refine (sum_le_sum fun j _ => write_bound h e p d c hr hd f hc hf j).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((Arm.series M τ).sum_le_tsum _ (fun j _ => (Arm.budget_pos M c.pos j).le))
    (column_nonneg M t K hc)

def unitCost (F : Frame κ) (t : Spacing) :=
  ∑ i, (max 1 (F.ends.unit.val/t.val))^(2*(F.ends.inner i).size)

def factor (F : Frame κ) (t : Spacing) (δ : ℝ) (i : Fin F.ends.count) :=
  ((F.ends.unit.val/t.val)^δ)^(F.ends.inner i).size

omit [Fintype κ] in
theorem factor_bound (F : Frame κ) (t : Spacing) (hδ : 0 ≤ δ) (hδ' : δ ≤ 2)
    (i : Fin F.ends.count) : ‖factor F t δ i‖ ≤ unitCost F t := by
  let v := F.ends.unit.val/t.val
  have hv : 0 < v := div_pos F.ends.unit.property t.property
  have hu : v^δ ≤ (max 1 v)^2 := by
    rw [← Real.rpow_natCast (max 1 v) 2]
    exact (Real.rpow_le_rpow hv.le (le_max_right _ _) hδ).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by simpa using hδ'))
  unfold factor
  rw [Real.norm_of_nonneg (pow_pos (Real.rpow_pos_of_pos hv _) _).le]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun i => (max 1 v)^(2*(F.ends.inner i).size)) (fun _ _ => by positivity) (mem_univ i))
  rw [pow_mul]
  exact pow_le_pow_left₀ (Real.rpow_pos_of_pos hv _).le hu _

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
