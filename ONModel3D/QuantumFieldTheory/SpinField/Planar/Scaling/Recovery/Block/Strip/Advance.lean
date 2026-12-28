module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Strip.Room
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Cube

/-! Moving a single face: read the new strip in the forward
direction for an inner record and in reverse for an outer one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Strip.Motion

open Finset NonGaussian MeasureTheory
open Stress.Fixed.Construction.Displacement.Report
open Layer (rect cmi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A : ℝ}
    {n m M : ℕ} {e : Site × Site} (t : Motion)

theorem advance (hν : IsFreeBoundaryState betaChi ν)
    (hA : 0 < A) (hc : White.Predict.Budget.Bound ν n 9 A)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : m*t.step ≤ n)
    (h : t.Between e) (hs : Size e n M) (B : Finset Site) :
    let b := ((M:ℝ)+2)^3 * A / m
    (Disjoint B (rect (inflate e (12*n))) →
      cmi ν ∅ B (rect t.enlarged) ≤ cmi ν ∅ B (rect t.edge) + b) ∧
    (B ⊆ rect (erode e (12*n)) → ∀ Ω : Finset Site, rect (inflate e (12*n)) ⊆ Ω →
      cmi ν ∅ B (Ω \ rect t.edge) ≤ cmi ν ∅ B (Ω \ rect t.enlarged) + b) := by
  intro b
  have hk := (Nat.le_mul_of_pos_left t.step hm).trans hp
  have hl := t.long h hs
  have hl' : 0 ≤ t.length := by omega
  constructor
  · intro hb
    have hm' : (t.face false).slab t.step ⊆ rect t.enlarged := by
      rw [t.difference hl']
      exact sdiff_subset
    have he : rect t.edge = rect t.enlarged \ (t.face false).slab t.step := by
      rw [t.difference hl',sdiff_sdiff_self_left,inter_eq_right.mpr t.included]
    rw [← sub_le_iff_le_add',Recovery.Layer.add_face hm' he]
    exact (t.face false).increment hν hA hc (t.fits h hs hk false) hm hp (t.inside hn hk hl)
      (hb.mono_right (t.guarded h hs hn hk false))

  intro hb Ω hΩ
  have hm' : (t.face true).slab t.step ⊆ Ω \ rect t.edge := by
    rw [t.difference hl']
    exact sdiff_subset_sdiff ((t.reaches h hk).trans hΩ) (Subset.refl _)
  have he : Ω \ rect t.enlarged = (Ω \ rect t.edge) \ (t.face true).slab t.step := by
    rw [t.difference hl']
    ext x
    simp only [mem_sdiff]
    have hi : x ∈ rect t.edge → x ∈ rect t.enlarged := fun hx => t.included hx
    tauto
  rw [← sub_le_iff_le_add',Recovery.Layer.add_face hm' he]
  exact (t.face true).increment hν hA hc (t.fits h hs hk true) hm hp
    (t.outside hn hk hl ((t.guarded h hs hn hk true).trans hΩ))
    ((t.avoided h hn hk true).mono_left hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Strip.Motion
