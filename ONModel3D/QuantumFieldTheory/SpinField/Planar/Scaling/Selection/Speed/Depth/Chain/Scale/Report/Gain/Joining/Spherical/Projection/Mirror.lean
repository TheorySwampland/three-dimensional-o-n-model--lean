module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Pass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Equivariance can be imposed after correcting the local
representatives. Reflection transports every weighted estimate
to the reflected center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

variable {X Y E : Type*} [Fintype X] [Fintype Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

    {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : V →L[ℝ] (Y → E)} {T : (X → E) →L[ℝ] V}
    {r : Z → X → ℝ} {s : Z → Y → ℝ} {P : Z → V ≃L[ℝ] V} {C : ℝ}

structure Mirror (Q : V →L[ℝ] (Y → E)) (T : (X → E) →L[ℝ] V)
    (r : Z → X → ℝ) (s : Z → Y → ℝ) (P : Z → V ≃L[ℝ] V) where
  L : (X → E) ≃ₗᵢ[ℝ] (X → E)
  M : (Y → E) ≃ₗᵢ[ℝ] (Y → E)
  N : V ≃ₗᵢ[ℝ] V
  move : Z → Z
  left : Function.Involutive L
  right : Function.Involutive M
  read : ∀ v, Q (N v) = M (Q v)
  step : ∀ x, T (L x) = N (T x)
  source : ∀ z x, weight (r z) (L x) = L (weight (r (move z)) x)
  target : ∀ z y, weight (s (move z)) (M y) = M (weight (s z) y)
  field : ∀ z v, P z (N v) = N (P (move z) v)

namespace Mirror

variable (m : Mirror Q T r s P) (d : Back Q T r s P C)

def reverse : (Y → E) →L[ℝ] (X → E) :=
  m.L.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (d.R.comp m.M.toContinuousLinearEquiv.toContinuousLinearMap)

theorem reverse_apply (y : Y → E) : m.reverse d y = m.L (d.R (m.M y)) := rfl

theorem transfer (y : Y → E) : T (m.reverse d y) = m.N (T (d.R (m.M y))) := m.step _

theorem weighted (z : Z) :
    ‖conjugate (weight (s z)) (weight (r z)) (m.reverse d)‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans d.small) fun v => ?_
  obtain ⟨y,rfl⟩ := (weight (V := fun _ : Y => E) (s z)).surjective v
  rw [intertwine,reverse_apply,m.source,m.L.norm_map]
  have h := ContinuousLinearMap.le_of_opNorm_le _ (d.weighted (m.move z))
    (weight (s (m.move z)) (m.M y))
  rw [intertwine,m.target,m.M.norm_map] at h
  exact h

def reflected : Back Q T r s P C where
  R := m.reverse d
  right y := by rw [transfer,m.read,d.right,m.right]
  small := by
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans d.small) fun y => ?_
    rw [reverse_apply,m.L.norm_map]
    exact (d.R.le_of_opNorm_le d.small _).trans_eq (by rw [m.M.norm_map])
  lift := by
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans d.small) fun y => ?_
    rw [ContinuousLinearMap.comp_apply,transfer,m.N.norm_map]
    exact ((T.comp d.R).le_of_opNorm_le d.lift (m.M y)).trans_eq (by rw [m.M.norm_map])
  weighted := m.weighted d
  localize z y := by rw [transfer,m.field,d.localize,m.target,transfer]

end Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
