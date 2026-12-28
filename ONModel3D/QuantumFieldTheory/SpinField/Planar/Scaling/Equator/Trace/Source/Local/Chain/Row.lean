module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Tuple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Short

/-! Prices for localizing a whole root and for discarding tuples
outside the cutoff. The masks and factorial weights are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report

open Critical NonGaussian MeasureTheory ProbabilityTheory
open Stress.Fixed Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (MeanAbs)
open Mesh.Chain.Detector (joint)
open Response.Probe (Sample Bounds)

open Response.Probe (unitMixed normal_eq)
open Mesh.Root (Trim)
open Mesh.Chain (Jet Flux)

variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law} {T : Grid.Table I}
    {U : Grid.Table J} {u : J ↪ I} {h a B M : ℝ} {m n : ℕ}

open scoped Classical

private theorem selected {Ω K : Type} [MeasurableSpace Ω] [Fintype K]
    {μ : Measure Ω} (P : K → Prop) [DecidablePred P] (F : Ω → K → ℝ) (E : K → ℝ)
    (m : ℕ) (he : ∀ i, P i → MeanAbs μ (fun p => F p i) (E i)) :
    MeanAbs μ (fun p => (m.factorial : ℝ)⁻¹ * ∑ i, if P i then F p i else 0)
      ((m.factorial : ℝ)⁻¹ * ∑ i, if P i then E i else 0) := by
  have h (i : K) : MeanAbs μ (fun p => if P i then F p i else 0)
      (if P i then E i else 0) := by
    by_cases hi : P i
    · simpa only [hi, ite_true] using he i hi
    simp only [hi, ite_false]
    exact MeanAbs.zero le_rfl
  have hs := MeanAbs.sum_price (s := Finset.univ)
    (f := fun p i => if P i then F p i else 0) (fun i _ => h i)
  exact hs.mul (le_of_eq (abs_of_nonneg (by positivity : 0 ≤ (m.factorial : ℝ)⁻¹)))

def row (ν : Grid.Law) (T : Grid.Table I) (V : Jet) (F : Flux) (M : ℝ) (m : ℕ)
    (p : Sample I) := Chain.rooted T ν (output T.signal p) M V F m

def rowCost (ν : Grid.Law) (T : Grid.Table I) (U : Grid.Table J) (u : J ↪ I)
    (V : Jet) (F : Flux) (h a B c M : ℝ) (n m : ℕ) :=
  (m.factorial : ℝ)⁻¹ * ∑ i : Fin m → J, if Grid.Included U M m i then
    near ν T U u V F h a B c n i else 0

theorem row_bound (ht : Bounds ν h a B T) (hu : Trim T U u M)
    (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B)
    (V : Jet) (F : Flux) (e : Fin n ↪ I × Fin 2) (c : ℝ) (m : ℕ) :
    MeanAbs (joint ν I).toMeasure (fun p =>
      (row ν T V F M m p - row ν U V F M m (Trim.restrict u p)) * mark T e c p)
      (rowCost ν T U u V F h a B c M n m) := by
  refine (selected (Grid.Included U M m)
    (fun p i => (entry ν T V F (u ∘ i) p - entry ν U V F i (Trim.restrict u p)) *
      mark T e c p)
    _ m (fun i _ => near_bound ht hu hh ha hB V F e c i)).congr ?_
  intro p
  rw [row, row, Chain.rooted, Chain.rooted, hu.sum_included, ← mul_sub,
    ← Finset.sum_sub_distrib, mul_assoc, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    by_cases hi : Grid.Included U M m i <;>
      simp only [entry, hi, ↓reduceIte, sub_zero, zero_mul]

def omittedCost (ν : Grid.Law) (T : Grid.Table I) (V : Jet) (F : Flux)
    (h a B c M : ℝ) (n : ℕ) (j : (Fin m → I) → Fin m) :=
  (m.factorial : ℝ)⁻¹ * ∑ i : Fin m → I, if Function.Injective i ∧ ¬Chain.close T M m i then
    remote ν T V F h a B c n i (j i) else 0

theorem omitted_bound (ht : Bounds ν h a B T) (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B)
    (V : Jet) (F : Flux) (e : Fin n ↪ I × Fin 2) (c M : ℝ) (j : (Fin m → I) → Fin m) :
    MeanAbs (joint ν I).toMeasure (fun p =>
      Chain.omitted T ν (output T.signal p) M V F m * mark T e c p)
      (omittedCost ν T V F h a B c M n j) := by
  refine (selected (fun i : Fin m → I => Function.Injective i ∧ ¬Chain.close T M m i)
    (fun p i => entry ν T V F i p * mark T e c p)
    _ m (fun i _ => remote_bound ht hh ha hB V F e c i (j i))).congr ?_
  intro p
  rw [Chain.omitted, mul_assoc, Finset.sum_mul]
  simp only [ite_mul, zero_mul, entry]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report
end
