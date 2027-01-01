module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Row
import Mathlib.Tactic.Positivity

/-! Uniform matrix price for all exterior measurements on a fixed
frame. The constant is independent of the scale and the label. -/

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

variable [Fintype κ]

def matrix (δ : ℝ) : M.support u s {x} →L[ℝ] κ → ℝ :=
  ContinuousLinearMap.pi (row h hk e z L δ)

def ceiling (M : Model F) (K H : ℝ) (t : Spacing) :=
  ∑ i, rowCost M K H t i

theorem ceiling_nonneg (M : Model F) (K : ℝ) (t : Spacing) (hh : 0 ≤ H) :
    0 ≤ ceiling M K H t := sum_nonneg fun i _ => row_nonneg _ _ _ i hh

theorem matrix_bound (hδ : 0 ≤ δ) (hδ' : δ ≤ 2) :
    ‖matrix h hk e z L δ‖ ≤ ceiling M K H t := by
  have hc := ceiling_nonneg M K t L.nonneg
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun y => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg _))).mpr fun i => ?_
  exact (row h hk e z L δ i).le_of_opNorm_le
    ((row_bound h hk e z L hδ hδ' i).trans
      (Finset.single_le_sum (fun j _ => row_nonneg M K t j L.nonneg) (mem_univ i))) y

omit [Fintype κ] in
theorem matrix_atom (δ : ℝ) (i : κ) (y : M.Label u s {x}) :
    matrix h hk e z L δ (M.atom y) i =
      ∑ j, (F.ends.left i j * correction F t δ j) * L.read (joint ρ t z j y) :=
  row_atom h hk e z L δ i y

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
