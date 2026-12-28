module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Short

/-! Summing the actual short-tuple errors at a fixed root. Only
retained positions occur in this sum. Each coefficient is evaluated
at its original physical location. -/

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


variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law}
    {T : Grid.Table (I ⊕ Fin 2)} {U : Grid.Table J}
    {e : J ↪ I ⊕ Fin 2} {h a B M : ℝ}

def row (ν : Grid.Law) (T : Grid.Table J) (u : Test) (M : ℝ) (n : ℕ) (p : Sample J) : ℝ :=
  Chain.rooted T ν (output T.signal p) M (motion u) (Flux.boundary u.stream) n

def rowPrice (ν : Grid.Law) (h a B : ℝ) (T : Grid.Table (I ⊕ Fin 2))
    (U : Grid.Table J) (e : J ↪ I ⊕ Fin 2) (u : Test) (c M : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ)⁻¹ *
    ∑ i : Fin n → J, if Grid.Included U M n i then shortPrice ν h a B T U e u c i else 0

theorem short_row (ht : Bounds ν h a B T) (he : Trim T U e M)
    (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B) (u : Test) (c : ℝ) (n : ℕ) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => (row ν T u M n p - row ν U u M n (Trim.restrict e p)) * (product T p - c))
      (rowPrice ν h a B T U e u c M n) := by
  let f (p : Sample (I ⊕ Fin 2)) (i : Fin n → J) :=
    if Grid.Included U M n i then
      (tuple ν T u (e ∘ i) p - tuple ν U u i (Trim.restrict e p)) * (product T p - c)
    else 0
  have hf (i : Fin n → J) : MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => f p i) (if Grid.Included U M n i then shortPrice ν h a B T U e u c i else 0) := by
    by_cases hi : Grid.Included U M n i
    · simp only [f, hi, ↓reduceIte]
      exact short_tuple ht he hh ha hB u c i
    simp only [f, hi, ↓reduceIte]
    exact MeanAbs.zero le_rfl
  have hg := MeanAbs.sum_price (s := Finset.univ) (f := f) (fun i _ => hf i)
  refine (hg.mul (le_of_eq (abs_of_nonneg (by positivity : 0 ≤ (n.factorial:ℝ)⁻¹)))).congr ?_
  intro p
  rw [row, row, Chain.rooted, Chain.rooted, he.sum_included, ← mul_sub,
    ← Finset.sum_sub_distrib, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : Grid.Included U M n i <;>
    simp only [f, tuple, hi, ↓reduceIte, sub_zero, zero_mul]

def rootPrice (ν : Grid.Law) (h a B : ℝ) (T : Grid.Table (I ⊕ Fin 2))
    (U : Grid.Table J) (e : J ↪ I ⊕ Fin 2) (u : Test) (c M : ℝ) : ℝ :=
  rowPrice ν h a B T U e u c M 2 + rowPrice ν h a B T U e u c M 3

theorem short_report (ht : Bounds ν h a B T) (he : Trim T U e M)
    (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B) (u : Test) (c : ℝ) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => (Root.report ν T u M p - Root.report ν U u M (Trim.restrict e p)) *
        (product T p - c))
      (rootPrice ν h a B T U e u c M) := by
  have hr := short_row ht he hh ha hB u c
  refine ((hr 2).add (hr 3)).congr ?_
  intro p
  rw [← add_mul, ← add_sub_add_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
