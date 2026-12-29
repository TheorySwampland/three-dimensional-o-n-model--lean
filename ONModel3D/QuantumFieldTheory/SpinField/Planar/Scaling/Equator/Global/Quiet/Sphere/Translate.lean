module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding
import Mathlib.Tactic.Linarith

/-! Passing a positive time separation through both hemisphere
projections. The incoming and outgoing records use the same field
realization and its translation-invariant reflection form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Recovery.Plane (space future past planeSpace futureSpace project mirror_preserving
  stationary reflected_complex supported common)
open Recovery.Plane.Embedding (pull)
open Recovery.Strong.Magnetic (info)
open Selection.Letter.Packet.Field.Annulus (move move_info move_add move_zero)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_lower zeroMirror_twice)
open scoped Topology ComplexInnerProductSpace

variable {μ : FieldLaw 2} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {a : ℕ → Spacing} {z : Spacing → Spacing}

private theorem transport {f : Field 2 → Field 2}
    (hf : MeasurePreserving f μ.toMeasure μ.toMeasure)
    {A B : Set (Point 2)} (he : @Measurable _ _ (info B) (info A) f)
    {x : Lp ℂ 2 μ.toMeasure} (hx : x ∈ lpMeas ℂ ℂ (info A) 2 μ.toMeasure) :
    pull hf x ∈ lpMeas ℂ ℂ (info B) 2 μ.toMeasure := by
  obtain ⟨g,hg,h⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hx
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨g ∘ f,hg.comp_measurable he,
      (Lp.coeFn_compMeasurePreserving x hf).trans (hf.quasiMeasurePreserving.ae_eq_comp h)⟩

private theorem cancel {f g : Field 2 → Field 2}
    (hf : MeasurePreserving f μ.toMeasure μ.toMeasure)
    (hg : MeasurePreserving g μ.toMeasure μ.toMeasure)
    (he : Function.LeftInverse g f) (x : Lp ℂ 2 μ.toMeasure) :
    pull hf (pull hg x) = x := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving _ hf).trans
    ((hf.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving x hg)).trans
      (.of_forall fun ω => congrArg x (he ω)))

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

include hν hS ha hl hn

private theorem from_past {x y : Lp ℂ 2 μ.toMeasure}
    (hx : x ∈ lpMeas ℂ ℂ (info past) 2 μ.toMeasure) (hy : y ∈ futureSpace μ) :
    ⟪x,(project μ y).val⟫ = ⟪x,y⟫ := by
  have hz := mirror_preserving hν hS hl
  have hh : pull hz x ∈ futureSpace μ := transport hz zeroMirror_lower hx
  have he := reflected_complex hν hS ha hl hn hh hy
  have hu := reflected_complex hν hS ha hl hn hh
    (supported hν hS ha hl hn (project μ y).property)
  have hp : project μ (project μ y).val = project μ y :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (project μ y).property)
  change ⟪pull hz (pull hz x),_⟫ = _ at he hu
  rw [cancel hz hz zeroMirror_twice] at he hu
  rw [hp] at hu
  exact hu.trans he.symm

theorem translated_inner {x y : Lp ℂ 2 μ.toMeasure}
    (hx : x ∈ futureSpace μ) (hy : y ∈ futureSpace μ) {v : Point 2} (hv : 0 ≤ v 0) :
    ⟪(project μ x).val, pull (stationary hν hS ha hl v) (project μ y).val⟫ =
      ⟪pull (mirror_preserving hν hS hl) x, pull (stationary hν hS ha hl v) y⟫ := by
  have hp : (project μ x).val ∈ lpMeas ℂ ℂ (info past) 2 μ.toMeasure :=
    UniqueCFT.Entropy.Kosaki.complex_lpMeas_le
      ((common hν hS ha hl hn).symm.le.trans inf_le_right) (project μ x).property
  have hf := stationary hν hS ha hl v
  have hb := stationary hν hS ha hl (-v)
  have hu : pull hb (project μ x).val ∈ lpMeas ℂ ℂ (info past) 2 μ.toMeasure := by
    apply transport hb (move_info (-v) ?_) hp
    intro w hw
    change (w - -v) 0 < 0 at hw
    rw [sub_neg_eq_add,Pi.add_apply] at hw
    exact show w 0 < 0 from by linarith
  have hw : pull hf y ∈ futureSpace μ := by
    apply transport hf (move_info v ?_) hy
    intro w hw
    change 0 < w 0 - v 0 at hw
    exact show 0 < w 0 from by linarith
  have hu' : Function.LeftInverse (move v) (move (-v)) := by
    intro ω
    rw [move_add,add_neg_cancel,move_zero]
  have hh : ⟪(project μ x).val,pull hf (project μ y).val⟫ =
      ⟪(project μ x).val,pull hf y⟫ := by
    rw [← (pull hb).inner_map_map,← (pull hb).inner_map_map _ (pull hf y),
      cancel hb hf hu',cancel hb hf hu']
    exact from_past hν hS ha hl hn hu hy
  refine hh.trans ?_
  rw [reflected_complex hν hS ha hl hn hx hw]
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (project μ x)
    (pull hf y)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
