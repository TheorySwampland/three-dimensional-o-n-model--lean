module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Crop

/-! Factor the physical translation cost before estimating either
the long tuples or the local posterior replacement. The same
centered magnetic product is used on both sides. -/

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

def factor (T : Grid.Table I) (V : Jet) (F : Flux) (h : ℝ)
    (i : Fin m → I) (d : Fin m → Axis) :=
  h⁻¹ ^ Chain.steps d * Chain.coefficient V F m (T.pos ∘ i) d

def entry (ν : Grid.Law) (T : Grid.Table I) (V : Jet) (F : Flux)
    (i : Fin m → I) (p : Sample I) :=
  Chain.atTuple T.pos ν T.signal T.velocity (output T.signal p) V F m i

theorem entry_eq (ν : Grid.Law) (T : Grid.Table I) (V : Jet) (F : Flux)
    (hh : 0 < h) (i : Fin m → I) (p : Sample I) :
    entry ν T V F i p = ∑ d, factor T V F h i d * unitMixed ν T h i d p := by
  unfold entry Chain.atTuple
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [normal_eq, factor, mul_mul_mul_comm, inv_pow, inv_mul_cancel₀
    (pow_ne_zero _ hh.ne'), one_mul]

def remote (ν : Grid.Law) (T : Grid.Table I) (V : Jet) (F : Flux)
    (h a B c : ℝ) (n : ℕ) (i : Fin m → I) (j : Fin m) :=
  ∑ d, |factor T V F h i d| * farCost ν T h a B c n i d j

theorem remote_bound (ht : Bounds ν h a B T) (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B)
    (V : Jet) (F : Flux) (e : Fin n ↪ I × Fin 2) (c : ℝ) (i : Fin m → I) (j : Fin m) :
    MeanAbs (joint ν I).toMeasure (fun p => entry ν T V F i p * mark T e c p)
      (remote ν T V F h a B c n i j) := by
  refine MeanAbs.congr (F := fun p => ∑ d, factor T V F h i d *
    (unitMixed ν T h i d p * mark T e c p)) ?_ ?_
  · exact MeanAbs.sum_price (fun d _ =>
      (far ht ha hB e c i d j).mul (c := factor T V F h i d) le_rfl)
  intro p
  simp only [entry_eq ν T V F hh, Finset.sum_mul, mul_assoc]

def near (ν : Grid.Law) (T : Grid.Table I) (U : Grid.Table J) (u : J ↪ I)
    (V : Jet) (F : Flux) (h a B c : ℝ) (n : ℕ) (i : Fin m → J) :=
  ∑ d, |factor U V F h i d| * trimCost ν T U u h a B c n i d

theorem near_bound (ht : Bounds ν h a B T) (hu : Trim T U u M)
    (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B)
    (V : Jet) (F : Flux) (e : Fin n ↪ I × Fin 2) (c : ℝ) (i : Fin m → J) :
    MeanAbs (joint ν I).toMeasure (fun p =>
      (entry ν T V F (u ∘ i) p - entry ν U V F i (Trim.restrict u p)) * mark T e c p)
      (near ν T U u V F h a B c n i) := by
  have he (d : Fin m → Axis) : factor T V F h (u ∘ i) d = factor U V F h i d := by
    rw [factor, factor, show T.pos ∘ (u ∘ i) = U.pos ∘ i from funext fun k => (hu.pos (i k)).symm]
  refine MeanAbs.congr (F := fun p => ∑ d, factor U V F h i d *
    ((unitMixed ν T h (u ∘ i) d p - unitMixed ν U h i d (Trim.restrict u p)) *
      mark T e c p)) ?_ ?_
  · exact MeanAbs.sum_price (fun d _ =>
      (trimmed ht hu ha hB e c i d).mul (c := factor U V F h i d) le_rfl)
  intro p
  simp only [entry_eq ν _ V F hh, he, ← Finset.sum_sub_distrib, Finset.sum_mul, ← mul_sub,
    mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report
end
