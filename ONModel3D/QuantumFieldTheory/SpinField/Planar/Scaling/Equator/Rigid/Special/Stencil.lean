module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Lattice
import Mathlib.Tactic.Ring

/-! Centered transport of a real magnetic word for the special
conformal field. The divergence includes the whole volume derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Selection Observation Observation.Estimate
open Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (coord coord_apply axisDerivative_coord)
open Observation.Lattice (value value_eq)
open UniqueCFT (wardVector sqLength)
open Trace.Motion (special)

def quadratic (i : Fin 3) (f : RealTest) : RealTest :=
  (2 : ℝ) • coord 0 (coord i f) - if i = 0 then ∑ j, coord j (coord j f) else 0

theorem quadratic_apply (i : Fin 3) (f : RealTest) (x : Point 2) :
    quadratic i f x = special.field x i * f x := by
  have hlen : sqLength x = ∑ j : Fin 3, x j * x j := rfl
  by_cases h : i = 0
  · subst i
    simp [quadratic,Trace.Motion.field,wardVector,hlen,coord_apply,Fin.sum_univ_three]
    ring
  simp [quadratic,Trace.Motion.field,wardVector,coord_apply,h]
  ring

theorem transport_div (f : RealTest) :
    special.transport f = -∑ i : Fin 3, axisDerivative i (quadratic i f) := by
  ext x
  simp [quadratic,Trace.Motion.transport,generator,Fin.sum_univ_three,axisDerivative_coord,
    coord_apply]
  ring

def stencil (a : Spacing) (g : RealTest) : RealTest :=
  -∑ i : Fin 3, central a i (quadratic i g)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {n : ℕ}

def variationAt (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) : ℝ :=
  ∑ j, value ν a l (Function.update f j (stencil a (f j)))

theorem variation_error (l : Fin n → Fin 2) (f : Fin n → RealTest)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, (spacing t).val ≤ 1 →
      |ConformalFieldTheory.Lattice.insert (boxLaw hν S t) l f (special.transport ∘ f) -
        variationAt ν (spacing t) l f| ≤ C * (spacing t).val ^ 2 := by
  choose B hB hb using fun (j : Fin n) (i : Fin 3) => central_error l f j hν i (quadratic i (f j))
  refine ⟨∑ j, ∑ i, B j i, Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun i _ => hB j i, fun t ht => ?_⟩
  simp only [ConformalFieldTheory.Lattice.insert,Function.comp_apply,variationAt,
    ← value_eq _ _ hν hS, ← slot_apply _ _ _ hν,transport_div, stencil,
    map_neg, map_sum, neg_sub_neg, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hb j i _ ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
