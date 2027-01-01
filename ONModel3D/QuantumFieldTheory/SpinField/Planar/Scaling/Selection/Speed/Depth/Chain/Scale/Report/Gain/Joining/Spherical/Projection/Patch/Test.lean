module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Joint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Turn a scalar reading on a face into a continuous functional
on the normal measures of the inner support. -/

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
    (i : Fin F.ends.count)

structure Local (M : Model F) (u : I → Space) (x : I) (s H : ℝ) where
  read : Graph → ℝ
  measurable : Measurable read
  nonneg : 0 ≤ H
  bound : ∀ g, M.Valid u (32*s) {x} g → |read g| ≤ H*M.price (32*s) g

variable {H : ℝ} (L : Local M u x s H)

def test (t ρ : Spacing) (y : M.Label u s {x}) :=
  L.read (joint ρ t z i y) / M.price s y.val

theorem measurable_test (t ρ : Spacing) : Measurable (test z i L t ρ) :=
  (L.measurable.comp ((measurable_union (image z ρ t (F.ends.outer i))).comp
    measurable_subtypeVal)).div ((M.measurable_price s).comp measurable_subtypeVal)

include h hk e in
theorem test_bound (y : M.Label u s {x}) :
    ‖test z i L t ρ y‖ ≤ H * payment M t K i := by
  rw [test,Real.norm_eq_abs,abs_div,abs_of_pos (M.price_pos _ _),div_le_iff₀ (M.price_pos _ _),
    mul_assoc H]
  exact (L.bound _ (joint_valid h hk e z i y)).trans
    (mul_le_mul_of_nonneg_left (joint_price h e z i y) L.nonneg)

def table : Table.Map (M.Label u s {x}) :=
  Table.ofBound (test z i L t ρ) (measurable_test z i L _ _) _ (test_bound h hk e z i L)

def read : M.support u s {x} →L[ℝ] ℝ :=
  (N.eval _).flip (table h hk e z i L)

theorem read_bound : ‖read h hk e z i L‖ ≤ H*payment M t K i := by
  have hw := mul_nonneg L.nonneg (payment_pos (M := M) (K := K) (t := t) i).le
  have hu : ‖table h hk e z i L‖ ≤ H*payment M t K i :=
    (Table.norm_le hw).mpr (test_bound h hk e z i L)
  refine ContinuousLinearMap.opNorm_le_bound _ hw fun y => ?_
  refine ((N.eval _ y).le_opNorm _).trans ?_
  rw [mul_comm (H*_)]
  exact mul_le_mul (((N.eval _).le_of_opNorm_le (N.norm_eval_le _) y).trans_eq (one_mul _))
    hu (norm_nonneg _) (norm_nonneg _)

theorem read_atom (y : M.Label u s {x}) :
    read h hk e z i L (M.atom y) = L.read (joint ρ t z i y) := by
  rw [Model.atom,map_smul,smul_eq_mul]
  change M.price s y.val * (L.read (joint ρ t z i y) / M.price s y.val) = _
  exact mul_div_cancel₀ _ (M.price_pos _ _).ne'

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
