module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Slab

/-! Bounded insertions supported on arbitrarily thin neighborhoods of a planar patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet

open Critical Scaling Strong Filter MeasureTheory
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open scoped Topology ComplexInnerProductSpace

open Footprint (patchGerm)
open Separation.Transfer (Square)
open Light.Plane (Whole)

structure Strip (a : ℕ → Spacing) (K : Set ℂ) where
  d : ℕ → ℝ
  w : ℕ → ℕ
  F : ℕ → SpinConfiguration 2 → ℝ
  width : Tendsto d atTop (𝓝 0)
  height : Tendsto (fun n => (w n : ℝ)*(a n).val) atTop (𝓝 0)
  positive : ∀ n, 0 < d n
  steps : ∀ n, 0 < w n
  even : ∀ n, Even (w n)
  measurable : ∀ n, Measurable (F n)
  bound : ∀ n σ, |F n σ| ≤ 1
  support : ∀ n, DependsOn (F n) (Height.slab (a n) (w n) K (d n))

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {K : Set ℂ}

def Strip.row (A : Strip a K) (n : ℕ) : Whole ν →L[ℂ] Whole ν :=
  slab hν (A.w n) (A.F n) (A.measurable n) (A.bound n)

theorem Strip.row_norm (A : Strip a K) (n : ℕ) : ‖A.row hν n‖ ≤ 1 :=
  slab_norm hν (A.w n) (A.F n) (A.measurable n) (A.bound n)

include r hν hS ha hl in
theorem exists_strip (X : Lp ℝ 2 μ.toMeasure)
    (hx : AEStronglyMeasurable[patchGerm μ K] X μ.toMeasure)
    (hb : ∀ᵐ ω ∂μ.toMeasure, |X ω| ≤ 1) :
    ∃ A : Strip a K, Square ρ (fun n => A.F n ∘ π n) (⇑X ∘ G) := by
  obtain ⟨d,w,F,hd,hw,hF,hs⟩ := Height.exists_thin_sequence hν hS ha hl r X hx hb
  exact ⟨⟨d,w,F,hd,hw,fun n => (hF n).1,fun n => (hF n).2.1,fun n => (hF n).2.2.1,
    fun n => (hF n).2.2.2.1,fun n => (hF n).2.2.2.2.1,fun n => (hF n).2.2.2.2.2⟩,hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet
end
