module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Test
import Mathlib.Tactic.Positivity

/-! Each exterior row is the same template linear combination as
on the ordinary slot. Prices and scalar amplitudes are kept
separate so the dimension may vary along the given arc. -/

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


variable {u : I → Space} {x : I} {H : ℝ}
    (h : Ready M K t) (hk : K = 4*M.radius) (e : UnitAt F K s ρ) (z : Anchor (u x))
    (L : Local M u x s H)

def correction (F : Frame κ) (t : Spacing) (δ : ℝ) (j : Fin F.ends.count) :=
  ((F.ends.unit.val/t.val)^δ)^(F.ends.outer j).size

def envelope (F : Frame κ) (t : Spacing) (j : Fin F.ends.count) :=
  (max 1 (F.ends.unit.val/t.val))^(2*(F.ends.outer j).size)

theorem correction_bound (F : Frame κ) (t : Spacing) (hδ : 0 ≤ δ) (hδ' : δ ≤ 2)
    (j : Fin F.ends.count) : ‖correction F t δ j‖ ≤ envelope F t j := by
  let v := F.ends.unit.val/t.val
  have hv : 0 < v := div_pos F.ends.unit.property t.property
  have hu : v^δ ≤ (max 1 v)^2 := by
    rw [← Real.rpow_natCast (max 1 v) 2]
    exact (Real.rpow_le_rpow hv.le (le_max_right _ _) hδ).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by simpa using hδ'))
  unfold correction envelope
  rw [Real.norm_of_nonneg (pow_pos (Real.rpow_pos_of_pos hv _) _).le,pow_mul]
  exact pow_le_pow_left₀ (Real.rpow_pos_of_pos hv _).le hu _

def row (δ : ℝ) (i : κ) : M.support u s {x} →L[ℝ] ℝ :=
  ∑ j, (F.ends.left i j * correction F t δ j) • read h hk e z j L

def rowCost (M : Model F) (K H : ℝ) (t : Spacing) (i : κ) :=
  ∑ j, (‖F.ends.left i j‖ * envelope F t j) * (H*payment M t K j)

theorem row_nonneg (M : Model F) (K : ℝ) (t : Spacing) (i : κ) (hh : 0 ≤ H) :
    0 ≤ rowCost M K H t i := by
  refine sum_nonneg fun j _ => mul_nonneg (mul_nonneg (norm_nonneg _) ?_)
    (mul_nonneg hh (payment_pos j).le)
  unfold envelope
  positivity

theorem row_bound (hδ : 0 ≤ δ) (hδ' : δ ≤ 2) (i : κ) :
    ‖row h hk e z L δ i‖ ≤ rowCost M K H t i := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  refine (norm_smul_le (F.ends.left i j * correction F t δ j) (read h hk e z j L)).trans ?_
  rw [norm_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (correction_bound F t hδ hδ' j) (norm_nonneg _))
    (read_bound ..) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (by unfold envelope; positivity))

theorem row_atom (δ : ℝ) (i : κ) (y : M.Label u s {x}) :
    row h hk e z L δ i (M.atom y) =
      ∑ j, (F.ends.left i j * correction F t δ j) * L.read (joint ρ t z j y) := by
  rw [row,_root_.sum_apply]
  exact sum_congr rfl fun j _ => by rw [_root_.smul_apply,read_atom,smul_eq_mul]

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
