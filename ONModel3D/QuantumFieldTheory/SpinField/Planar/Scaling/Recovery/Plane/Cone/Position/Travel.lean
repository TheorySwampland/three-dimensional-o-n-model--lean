module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Translate
import Mathlib.Tactic.FinCases

/-! Each row-dependent ray move is the translation by the corresponding
signed, even lattice displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Plane (place)
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Plane (family)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

theorem offset2_apply (i : Fin 2) (b : Bool) (k : ℕ) :
    offset2 i b k i = if b then 2*(k:ℤ) else -(2*(k:ℤ)) := by
  simp [offset2]

private theorem place_single (i : Fin 2) (a : ℤ) :
    place (Pi.single i a) = (Pi.single i.succ a : Site) := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [place]

theorem turn_pow (i : Fin 2) (b : Bool) (k : ℕ) :
    (Ray.turn hν i b)^k = transport hν (offset2 i b k) := by
  let a : ℤ := if b then 2 else -2
  have ht : Ray.turn hν i b =
      spatial hν (Pi.single i.succ a) (transverse_plane i a) := by
    cases b
    · change star (Cone.U hν i ^ 2) = spatial hν (Pi.single i.succ (-2)) _
      rw [Cone.U_sq,ContinuousLinearMap.star_eq_adjoint,spatial_adjoint]
      congr 1
      rw [Pi.single_neg]
    · exact Cone.U_sq hν i
  rw [ht,spatial_pow,transport,offset2]
  congr 1
  rw [place_single]
  funext j
  by_cases hj : j = i.succ
  · subst j
    cases b <;> simp [a,Pi.smul_apply,mul_comm]
  · simp [Pi.smul_apply,Pi.single_eq_of_ne hj]

def travel (i : Fin 2) (b : Bool) (p : ℕ → ℕ) (ξ : Ultra.sections (family ν)) :
    Ultra.sections (family ν) :=
  ⟨fun n => transport hν (offset2 i b (p n)) (ξ.val n), by
    obtain ⟨C,hC⟩ := ξ.property
    exact ⟨C,fun n => by simpa only [transport,spatial_norm] using hC n⟩⟩

theorem travel_apply (i : Fin 2) (b : Bool) (p : ℕ → ℕ) (ξ : Ultra.sections (family ν)) (n : ℕ) :
    (travel hν i b p ξ).val n = transport hν (offset2 i b (p n)) (ξ.val n) := rfl

theorem move_vector (U : Ultrafilter ℕ) (i : Fin 2) (b : Bool) (p : ℕ → ℕ)
    (ξ : Ultra.sections (family ν)) :
    Ray.move hν U i b p (Ultra.vector U ξ) = Ultra.vector U (travel hν i b p ξ) := by
  rw [Ray.move,Ray.raiseTo,Ultra.operator_vector]
  apply congrArg (Ultra.vector U)
  apply Subtype.ext
  funext n
  change (Ray.turn hν i b ^ p n) (ξ.val n) = _
  rw [turn_pow,travel_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position
end
