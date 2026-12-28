module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Assembly

/-! Long tuples tested against the marked product. Each tuple can
choose its own separated vertex. Tuples whose geometric coefficient
vanishes are charged nothing, even if they have no protection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh Posterior
open Mesh.Root (Trim)
open Chain (MeanAbs)
open Chain.Detector (joint)
open scoped Classical


variable {I : Type} [Fintype I] {ν : Grid.Law}
    {T : Grid.Table (I ⊕ Fin 2)} {h a B : ℝ} {n : ℕ}

def longTuplePrice (ν : Grid.Law) (h a B : ℝ) (T : Grid.Table (I ⊕ Fin 2))
    (u : Test) (c : ℝ) (i : Fin n → I ⊕ Fin 2) (j : Fin n) : ℝ :=
  ∑ d, |physicalWeight T u h i d| *
    farPrice (I ⊕ Fin 2) a B c (Trim.distance (normal T h) ν i d j)

theorem long_tuple (ht : Bounds ν h a B T) (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B)
    (u : Test) (c : ℝ) (i : Fin n → I ⊕ Fin 2) (j : Fin n) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => tuple ν T u i p * (product T p - c))
      (longTuplePrice ν h a B T u c i j) := by
  refine MeanAbs.congr (F := fun p => ∑ d, physicalWeight T u h i d *
    (unitMixed ν T h i d p * (product T p - c))) ?_ ?_
  · exact MeanAbs.sum_price (fun d _ =>
      (far_weighted ht ha hB i d j c).mul (c := physicalWeight T u h i d) le_rfl)
  intro p
  simp only [tuple_eq ν T u hh, Finset.sum_mul, mul_assoc]

def omittedPrice (ν : Grid.Law) (h a B : ℝ) (T : Grid.Table (I ⊕ Fin 2))
    (u : Test) (c M : ℝ) (j : (Fin n → I ⊕ Fin 2) → Fin n) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∑ i : Fin n → I ⊕ Fin 2,
    if Function.Injective i ∧ ¬Chain.close T M n i then longTuplePrice ν h a B T u c i (j i)
    else 0

theorem long_row (ht : Bounds ν h a B T) (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B)
    (u : Test) (c M : ℝ) (j : (Fin n → I ⊕ Fin 2) → Fin n) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => Chain.omitted T ν (output T.signal p) M (motion u) (Flux.boundary u.stream) n *
        (product T p - c)) (omittedPrice ν h a B T u c M j) := by
  let f (p : Sample (I ⊕ Fin 2)) (i : Fin n → I ⊕ Fin 2) :=
    if Function.Injective i ∧ ¬Chain.close T M n i then
      tuple ν T u i p * (product T p - c) else 0
  have hf (i : Fin n → I ⊕ Fin 2) : MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => f p i)
      (if Function.Injective i ∧ ¬Chain.close T M n i then
        longTuplePrice ν h a B T u c i (j i) else 0) := by
    by_cases hi : Function.Injective i ∧ ¬Chain.close T M n i
    · simp only [f, ite_eq_left hi]
      exact long_tuple ht hh ha hB u c i (j i)
    simp only [f, ite_eq_right hi]
    exact MeanAbs.zero le_rfl
  have hg := MeanAbs.sum_price (s := Finset.univ) (f := f) (fun i _ => hf i)
  refine (hg.mul (le_of_eq (abs_of_nonneg (by positivity : 0 ≤ (n.factorial:ℝ)⁻¹)))).congr ?_
  intro p
  rw [Chain.omitted, mul_assoc, Finset.sum_mul]
  simp only [ite_mul, zero_mul, f, tuple]

structure Selection (I : Type) where
  pair : (Fin 2 → I) → Fin 2
  triple : (Fin 3 → I) → Fin 3

def longPrice (ν : Grid.Law) (h a B : ℝ) (T : Grid.Table (I ⊕ Fin 2))
    (u : Test) (c M : ℝ) (j : Selection (I ⊕ Fin 2)) : ℝ :=
  omittedPrice ν h a B T u c M j.pair + omittedPrice ν h a B T u c M j.triple

theorem long_defect (ht : Bounds ν h a B T) (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B)
    (u : Test) (c M : ℝ) (j : Selection (I ⊕ Fin 2)) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => Chain.defect T ν (output T.signal p) M (motion u) (Flux.boundary u.stream) *
        (product T p - c)) (longPrice ν h a B T u c M j) := by
  refine ((long_row ht hh ha hB u c M j.pair).add
    (long_row ht hh ha hB u c M j.triple)).congr ?_
  intro p
  rw [Chain.defect, add_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
