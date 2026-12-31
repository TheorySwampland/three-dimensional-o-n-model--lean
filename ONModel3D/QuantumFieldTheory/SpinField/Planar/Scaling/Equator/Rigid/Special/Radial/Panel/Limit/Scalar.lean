module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Approach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Reality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Identify the incoming and outgoing time rows with heated
matrix elements. The normal index is 2 on the lattice and 0 on
the physical plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel

open QFTInfra.Foundation NonGaussian Critical MeasureTheory Filter
open Equator.Loop.Time.Light.Plane (origin Hilbert nested_le)
open Axis.Purity.Insert (Grid Column germ germ_real)
open Axis.Purity.Insert.Rotation (sign π cellValue)
open Planar.Recovery.Plane.Cone.Physical (translation)
open Cylinder (point)
open scoped Topology InnerProductSpace ComplexConjugate

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν u t}
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (K : Column g) {V : Point 2 → Point 2} {s b τ : ℝ}

local notation "H" => Hilbert hν (nested_le u hW) g.tends
local notation "Ω" => origin hν (nested_le u hW) g.tends
local notation "R" => travel (translation hν hW g.tends)
local notation "U₀" => time R
local notation "κ" => (fun a : ℝ =>
  Equator.Loop.Time.Light.Plane.time hν (nested_le u hW) g.tends ((a:ℂ)*Complex.I))
local notation "P₀" => germ hW K


namespace Limit

def multiplier (j : Fin 3) : ℂ := if j = 2 then 1 else Complex.I

private theorem sign_eq (j : Fin 3) :
    ((sign 2 * sign j : ℝ) : ℂ) =
      conj (-multiplier j) * Axis.Purity.Insert.phase (π j) := by
  fin_cases j <;>
    simp [multiplier,sign,π,Equiv.swap_apply_def,Axis.Purity.Insert.phase,Complex.I_mul_I]

theorem scalar (j : Fin 3) (a b t : ℝ) (z : ℂ) (w x : H) :
    conj (Opening.element hW K 2 j (point t z) a b w x) =
      -multiplier j * conj ⟪R (0,-z) w,(P₀).op (π j) a b (R (0,-z) x)⟫_ℂ := by
  rw [Opening.element,show Opening.lateral (point t z) = z by rfl,
    show π 2 = 0 from Equiv.swap_apply_right 0 2,Inversion.cell_zero,
    ← Complex.coe_smul,sign_eq,mul_smul,_root_.smul_apply,inner_smul_right,
    map_mul,starRingEnd_self_apply]
  rfl

theorem shifted (j : Fin 3) (τ : ℝ) (z : ℂ) (w x : H) :
    Trace.matrix P₀ w x j τ (0,z) =
      ⟪R (0,-z) w,(P₀).op j τ τ (R (0,-z) x)⟫_ℂ := by
  rw [Trace.matrix,← (R (-(0,z))).inner_map_map w,
    ← (travel_shift (translation hν hW g.tends)).symm (0,z) ((P₀).op _ _ _ _),
    LinearIsometryEquiv.apply_symm_apply]
  simp only [Prod.neg_mk,neg_zero]

theorem incoming (j : Fin 3) (ht : 0 < τ) (hu : 2*τ < s-b) (z : ℂ) (w x : H) :
    conj (Opening.element hW K 2 j (point (s-τ) z) τ (s-τ-b) w x) =
      -multiplier j * conj (Trace.matrix P₀ w (κ (s-b-2*τ) x) (π j) τ (0,z)) := by
  have hp := sub_pos.mpr hu
  rw [scalar,shifted,← plane_commute hν hW g.tends _ hp.le,
    ← mul_apply_eq_comp,(P₀).right _ ht ht hp.le,
    show s-b-2*τ+τ = s-τ-b by ring]

theorem outgoing (j : Fin 3) (ht : 0 < τ) (hu : τ < b) (s : ℝ) (z : ℂ) (x : H) :
    conj (Opening.element hW K 2 j (point (s+τ) z) b τ Ω x) =
      -multiplier j * conj (Trace.matrix P₀ Ω x (π j) τ (0,z)) := by
  have hp := sub_pos.mpr hu
  have he := (P₀).left (π j) ht ht hp.le
  rw [sub_add_cancel] at he
  have hv : κ (b-τ) Ω = Ω :=
    Equator.Loop.Time.Light.Plane.time_origin hν (nested_le u hW) g.tends (by simpa using hp.le)
  rw [scalar,shifted,← he,mul_apply_eq_comp,
    ← plane_symm hν hW g.tends _ hp,plane_commute hν hW g.tends _ hp.le,hv]

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel
end
