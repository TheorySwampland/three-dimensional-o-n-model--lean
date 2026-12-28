module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Extract

/-! All localized chain rows are square integrable, even before
the external magnetic signals are integrated. Thus averaging an
arbitrary continuous spin product can be done one root at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report

open Critical NonGaussian MeasureTheory ProbabilityTheory
open Stress.Fixed Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (MeanAbs)
open Mesh.Chain.Detector (joint)
open Response.Probe (Sample Bounds)

open Mesh.Chain (Jet Flux Potential)
open Mesh.Root (Trim)
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {T : Grid.Table I} {U : Grid.Table J}
    {ν : Grid.Law} {h a B M : ℝ} {V : Jet} {F : Flux} {H : Potential}

def root (ν : Grid.Law) (T : Grid.Table I) (V : Jet) (F : Flux) (M : ℝ) (p : Sample I) :=
  row ν T V F M 2 p + row ν T V F M 3 p

theorem row_two (ht : Bounds ν h a B T) (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B)
    (V : Jet) (F : Flux) (M : ℝ) (m : ℕ) :
    MemLp (row ν T V F M m) 2 (joint ν I).toMeasure := by
  let G (i : Fin m → I) (p : Sample I) := if Grid.Included T M m i then
    entry ν T V F i p else 0
  have hg (i : Fin m → I) : MemLp (G i) 2 (joint ν I).toMeasure := by
    by_cases hi : Grid.Included T M m i
    · simp only [G, hi, ite_true, entry_eq ν T V F hh]
      refine memLp_finsetSum _ fun d _ => ?_
      have hx := ht.mixed_square ha hB i d
      exact ((memLp_two_iff_integrable_sq hx.measurable.aestronglyMeasurable).mpr
        hx.integrable).const_mul _
    simp only [G, hi, ite_false]
    exact memLp_const _
  exact (memLp_finsetSum Finset.univ (fun i _ => hg i)).const_mul (m.factorial : ℝ)⁻¹

theorem root_two (ht : Bounds ν h a B T) (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B)
    (V : Jet) (F : Flux) (M : ℝ) :
    MemLp (root ν T V F M) 2 (joint ν I).toMeasure :=
  (row_two ht hh ha hB V F M 2).add (row_two ht hh ha hB V F M 3)

namespace Patch

theorem two (D : Patch T V F M) (ht : Bounds ν h a B T) (hh : 0 < h)
    (ha : 0 < a) (hB : 1 ≤ B) :
    MemLp (fun p => D.read ν p) 2 (joint ν I).toMeasure := by
  cases D with
  | flat _ => exact memLp_const _
  | keep labels U u hu =>
    let _ := labels
    exact (root_two (ht.trim hu) hh ha hB V F M).comp_measurePreserving
      (Trim.preserving_restrict ν u)

def value (ν : Grid.Law) (X : Observable) : Patch T V F M → ℝ
  | .flat _ => 0
  | .keep labels U _ _ =>
    letI := labels
    ∫ σ, Grid.centered ν (Response.Probe.mean (root ν U V F M)) σ * X σ ∂ν.toMeasure

theorem value_eq (D : Patch T V F M) (ht : Bounds ν h a B T) (hh : 0 < h)
    (ha : 0 < a) (hB : 1 ≤ B) {X : Observable} (hx : Continuous X) :
    (∫ p, D.read ν p * (X p.1 - ∫ σ, X σ ∂ν.toMeasure) ∂(joint ν I).toMeasure) =
      D.value ν X := by
  cases D with
  | flat _ => simp [value, read]
  | @keep J labels U u hu =>
    let _ := labels
    have hz := root_two (ht.trim hu) hh ha hB V F M
    let Y (p : Sample J) := root ν U V F M p * (X p.1 - ∫ σ, X σ ∂ν.toMeasure)
    have hp : MeasurePreserving (Trim.restrict u) (joint ν I).toMeasure
        (joint ν J).toMeasure := Trim.preserving_restrict ν u
    have hy : AEStronglyMeasurable Y (joint ν J).toMeasure :=
      hz.aestronglyMeasurable.mul ((hx.measurable.comp measurable_fst).sub
        measurable_const).aestronglyMeasurable
    rw [← hp.map_eq] at hy
    have he := integral_map hp.aemeasurable hy
    rw [hp.map_eq] at he
    exact he.symm.trans (Response.Probe.centered_identity hz hx)

end Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report
end
