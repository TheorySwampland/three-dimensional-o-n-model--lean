module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Displacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Real spatial displacements on the same physical space as the vacuum and time evolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical

open Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light (Index mesh)
open Light.Ultra (operator operators vector)
open Light.Plane (nested nested_le Hilbert toWhole observe time count family Whole)
open Cone.Ray (Ambient smooth)
open scoped Topology ComplexInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "J" => toWhole hν hW ht
local notation "τ" => time hν (nested_le U hW) ht
local notation "Ω" => Light.Plane.origin hν (nested_le U hW) ht
local notation "V∞" => nested U W
local notation "hV" => nested_le U hW

open Cone.Position

def shift (y : ℂ) : H →L[ℂ] H :=
  Light.Recover.pullback J (displacement hν U t y)

theorem offset_bound (t : ℕ → ℝ) (y : ℂ) (n : ℕ) (i : Fin 2) :
    |(Position.offset t y n i : ℝ)| ≤ (2 * ‖y‖ + 1) * Real.exp (t n) := by
  rw [Position.offset,two_nsmul,Pi.add_apply,Pi.add_apply,Int.cast_add,← two_mul,abs_mul,
    abs_of_pos zero_lt_two]
  linarith only [halfSteps_bound t y n i, Real.exp_pos (t n)]

theorem embed_shift (y : ℂ) (x : H) :
    J (shift hν hW ht y x) = displacement hν U t y (J x) := by
  refine pullback_action J _ (Light.Plane.prepared_total hν hV ht) ?_ x
  intro z hz
  obtain ⟨ξ,hξ,he⟩ := Light.Plane.prepared_discrete hν hW ht hz
  have hm := ride_discrete hν (R := 2*‖y‖+1) (by positivity) (offset_bound t y) hξ
  obtain ⟨w,_,hw⟩ := discrete_prepared hν hW ht hm
  refine ⟨w,?_⟩
  rw [← he,displacement,motion_vector,hw]


theorem shift_zero : shift hν hW ht 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply (J).injective
  rw [embed_shift,displacement_zero]
  rfl

theorem shift_origin (y : ℂ) : shift hν hW ht y Ω = Ω := by
  apply (J).injective
  rw [embed_shift,Light.Plane.toWhole_origin,displacement,motion_vector]
  apply congrArg (vector U)
  apply Subtype.ext
  funext n
  exact transport_vacuum hν _

theorem shift_contract (y : ℂ) (x : H) : ‖shift hν hW ht y x‖ ≤ ‖x‖ := by
  rw [← (J).norm_map (shift hν hW ht y x),embed_shift,← (J).norm_map x]
  exact ((displacement hν U t y).le_of_opNorm_le (displacement_norm hν U t y) _).trans_eq
    (one_mul _)

theorem embed_heat {s : ℝ} (hs : 0 < s) (x : H) :
    J (τ ((s:ℂ)*Complex.I) x) = smooth hν U (count t s) (J x) :=
  Light.Plane.toWhole_heat hν hW ht hs x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical
end
