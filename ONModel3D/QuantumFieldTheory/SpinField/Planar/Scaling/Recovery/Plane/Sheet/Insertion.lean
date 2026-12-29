module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Symmetric

/-! The symmetric insertion intertwines multiplication on the entire magnetic subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet

open Critical Scaling Strong Filter MeasureTheory
open Recovery.Plane.Embedding
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open scoped Topology ComplexInnerProductSpace

open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Light.Plane (Whole timeTranslate)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {K : Set ℂ} (A : Strip a K)

def Strip.insertion (hν : IsFreeBoundaryState betaChi ν)
    (hv : (V : Filter Light.Index) ≤ Light.mesh U) (ht : Tendsto t U atTop)
    (A : Strip a K) :
    Light.Plane.physical hν hv ht →L[ℂ] Light.Plane.physical hν hv ht :=
  symm hν hv ht (A.row_norm hν)

theorem Strip.insertion_norm :
    ‖A.insertion hν hv (ht.mono_left hu)‖ ≤ 1 :=
  symm_norm hν hv (ht.mono_left hu) (A.row_norm hν)

theorem Strip.insertion_inner (x y : Light.Plane.physical hν hv (ht.mono_left hu)) :
    ⟪x,A.insertion hν hv (ht.mono_left hu) y⟫ = ⟪A.insertion hν hv (ht.mono_left hu) x,y⟫ :=
  symm_inner hν hv (ht.mono_left hu) (A.row_norm hν) x y

theorem Strip.insertion_sector {H : Field 2 → ℝ} (hH : Measurable[zeroRecord] H)
    (hb : ∀ φ, |H φ| ≤ 1)
    (hs : Tendsto (fun n => ∫ ξ, (A.F n (π n ξ) - H (G ξ))^2 ∂ρ) atTop (𝓝 0))
    (x : space μ) :
    A.insertion hν hv (ht.mono_left hu) (sector r hν hS ha hl hn hu hv ht he x) =
      sector r hν hS ha hl hn hu hv ht he (multiplier μ H hH hb x) := by
  apply symm_apply hν hv (ht.mono_left hu) (A.row_norm hν)
  · apply read_of_limit r hν hS ha hl hn hu hv ht he
    exact slab_limit r hν hS ha hl hn A.height A.measurable A.bound hH hb hs x
  · apply read_of_limit r hν hS ha hl hn hu hv ht he
    exact adjoint_limit r hν hS ha hl hn A.height A.measurable A.bound hH hb hs x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet
end
