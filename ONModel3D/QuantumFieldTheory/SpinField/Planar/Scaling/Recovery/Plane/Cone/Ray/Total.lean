module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Prepared

/-! Positive heat preserves totality of the prepared vectors. Matrix
elements between these heated vectors determine an operator. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray

theorem ext_of_total {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Z : Set E} {H A B : E →L[ℂ] E}
    (hd : (Submodule.span ℂ Z).topologicalClosure = ⊤) (hh : DenseRange H)
    (he : ∀ x ∈ Z, ∀ y ∈ Z, inner ℂ (H x) (A (H y)) = inner ℂ (H x) (B (H y))) : A = B := by
  have hs : Dense (Submodule.span ℂ (H '' Z) : Set E) := by
    apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
    simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe] using
      hh.topologicalClosure_map_submodule hd
  apply ContinuousLinearMap.ext_on hs
  rintro _ ⟨y, hy, rfl⟩
  have hrow : innerSL ℂ (A (H y)) = innerSL ℂ (B (H y)) := by
    apply ContinuousLinearMap.ext_on hs
    rintro _ ⟨x, hx, rfl⟩
    simpa only [innerSL_apply_apply, inner_conj_symm] using congrArg (starRingEnd ℂ) (he x hx y hy)
  exact ext_inner_right ℂ fun z => DFunLike.congr_fun hrow z

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Plane (Hilbert Prepared prepared_total time time_dense)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    {t : ℕ → ℝ} (hν : IsFreeBoundaryState betaChi ν) (hv : (V : Filter Index) ≤ mesh U)
    (ht : Tendsto t U atTop) {s : ℝ}

local notation "K" => Hilbert hν hv ht
local notation "Heat" => time hν hv ht ((s : ℂ) * Complex.I)

theorem prepared_ext (hs : 0 < s) {A B : K →L[ℂ] K}
    (he : ∀ x, Prepared hν hv ht x → ∀ y, Prepared hν hv ht y →
      inner ℂ (Heat x) (A (Heat y)) = inner ℂ (Heat x) (B (Heat y))) : A = B :=
  ext_of_total (prepared_total hν hv ht) (time_dense hν hv ht hs) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray
end
