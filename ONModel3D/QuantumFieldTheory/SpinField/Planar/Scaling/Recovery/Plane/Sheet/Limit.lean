module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Coupled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Slab
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Multiplier

/-! The two orientations of a shrinking slab act by the same magnetic multiplier. -/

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
    {w : ℕ → ℕ} (hw : Tendsto (fun n => (w n : ℝ) * (a n).val) atTop (𝓝 0))
    {F : ℕ → SpinConfiguration 2 → ℝ} {H : Field 2 → ℝ}
    (hF : ∀ n, Measurable (F n)) (hf : ∀ n σ, |F n σ| ≤ 1)
    (hH : Measurable[zeroRecord] H) (hb : ∀ φ, |H φ| ≤ 1)
    (hs : Tendsto (fun n => ∫ ξ, (F n (π n ξ) - H (G ξ))^2 ∂ρ) atTop (𝓝 0))

include hS ha hl hn hw hs

theorem slab_limit (x : space μ) :
    Tendsto (fun n => insert (r.mesh n) face_le (slab hν (w n) (F n) (hF n) (hf n)
      ((lattice r x).val n))) atTop
        (𝓝 (Embedding.pull r.field (multiplier μ H hH hb x).val)) := by
  have ht := shrink r hν hS ha hl (m := fun n => (w n : ℤ))
    (by simpa only [Int.cast_natCast] using hw)
    (x := x.val) (u := fun n => ((lattice r x).val n).val)
    (lattice_limit r hν hS ha hl hn x)
  apply project_limit r hν hS ha hl hn (x := multiplier μ H hH hb x)
  rw [multiplier_apply]
  exact (multiply_limit r hF hf (hH.mono zeroRecord_le le_rfl) hb hs ht)

theorem adjoint_limit (x : space μ) :
    Tendsto (fun n => insert (r.mesh n) face_le ((slab hν (w n) (F n) (hF n) (hf n)).adjoint
      ((lattice r x).val n))) atTop
        (𝓝 (Embedding.pull r.field (multiplier μ H hH hb x).val)) := by
  simp only [slab_adjoint_apply]
  have ht := multiply_limit r hF hf (hH.mono zeroRecord_le le_rfl) hb hs (x := x.val)
    (u := fun n => ((lattice r x).val n).val) (lattice_limit r hν hS ha hl hn x)
  apply project_limit r hν hS ha hl hn (x := multiplier μ H hH hb x)
  rw [multiplier_apply]
  exact (shrink r hν hS ha hl (m := fun n => -(w n : ℤ))
      (by simpa only [Int.cast_neg,Int.cast_natCast,neg_mul,neg_zero] using hw.neg) ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet
end
