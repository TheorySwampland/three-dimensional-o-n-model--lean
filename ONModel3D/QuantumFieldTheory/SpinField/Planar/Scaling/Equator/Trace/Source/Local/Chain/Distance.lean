module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Distance

/-! Test the local posterior error against the full marked product.
Only marginal output moments and the variation distance of coupled
posterior laws enter the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report

open Critical NonGaussian MeasureTheory ProbabilityTheory
open Stress.Fixed Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (MeanAbs)
open Mesh.Chain.Detector (joint)
open Response.Probe (Sample Bounds)

open Response.Probe (normal unitMixed mixedPrice square_sub weighted_abs)
open Mesh.Root (Trim)

variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law} {T : Grid.Table I}
    {U : Grid.Table J} {u : J ↪ I} {h a B M C E : ℝ} {m n : ℕ}

def price (A B E : ℝ) :=
  Real.sqrt E * Real.sqrt (Real.sqrt A * Real.sqrt B)

theorem weighted (ht : Bounds ν h a B T) (ha : 0 < a) (hB : 1 ≤ B)
    (e : Fin n ↪ I × Fin 2) (c : ℝ) {F : Sample I → ℝ}
    (hf : Cluster.Square (joint ν I).toMeasure F C)
    (hd : (∫ p, |F p| ∂(joint ν I).toMeasure) ≤ E) :
    MeanAbs (joint ν I).toMeasure (fun p => F p * mark T e c p)
      (price C (markCost a B c n) E) := by
  have hm := mark_square ht ha hB e c
  have hi := (memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable).mpr hf.integrable
  have hj := (memLp_two_iff_integrable_sq
    (measurable_mark ht e c).aestronglyMeasurable).mpr hm.mean_integrable
  exact ⟨hi.integrable_mul hj, weighted_abs hf hm hd⟩

def farCost (ν : Grid.Law) (T : Grid.Table I) (h a B c : ℝ) (n : ℕ)
    (i : Fin m → I) (d : Fin m → Axis) (j : Fin m) :=
  price (mixedPrice a B I) (markCost a B c n)
    (Trim.meanPrice I I a B (Trim.distance (normal T h) ν i d j))

theorem far (ht : Bounds ν h a B T) (ha : 0 < a) (hB : 1 ≤ B)
    (e : Fin n ↪ I × Fin 2) (c : ℝ) (i : Fin m → I) (d : Fin m → Axis) (j : Fin m) :
    MeanAbs (joint ν I).toMeasure (fun p => unitMixed ν T h i d p * mark T e c p)
      (farCost ν T h a B c n i d j) :=
  weighted ht ha hB e c (ht.mixed_square ha hB i d)
    (Trim.far_derivative (T := normal T h) ha hB ht.signal ht.velocity i d j)

def trimCost (ν : Grid.Law) (T : Grid.Table I) (U : Grid.Table J) (u : J ↪ I)
    (h a B c : ℝ) (n : ℕ) (i : Fin m → J) (d : Fin m → Axis) :=
  price (2 * (mixedPrice a B I + mixedPrice a B J)) (markCost a B c n)
    (Trim.meanPrice I J a B (Trim.variation (normal T h) (normal U h) u ν i d))

theorem trimmed (ht : Bounds ν h a B T) (hu : Trim T U u M)
    (ha : 0 < a) (hB : 1 ≤ B) (e : Fin n ↪ I × Fin 2) (c : ℝ)
    (i : Fin m → J) (d : Fin m → Axis) :
    MeanAbs (joint ν I).toMeasure (fun p =>
      (unitMixed ν T h (u ∘ i) d p - unitMixed ν U h i d (Trim.restrict u p)) *
        mark T e c p) (trimCost ν T U u h a B c n i d) := by
  have h := square_sub (ht.mixed_square ha hB (u ∘ i) d)
    (((ht.trim hu).mixed_square ha hB i d).comap (Trim.preserving_restrict ν u))
  refine weighted ht ha hB e c h ?_
  exact Cluster.mean_gap ha hB ht.signal ht.velocity (ht.trim hu).signal (ht.trim hu).velocity
    (ρ := joint ν I) (MeasurePreserving.id _) (Trim.preserving_restrict ν u)
    (u ∘ i) i d d (.of_forall fun p k b => hu.report p.1 p.2 (i k) b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report
end
