module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Form
public import UniqueCFT.Entropy.Kosaki.GermComplex
public import UniqueCFT.Entropy.Planar.Space

/-! The complex time-zero representation of a magnetic cluster law.
Projection gives the reflection form on positive-time vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane

open Critical Scaling Filter MeasureTheory
open Strong.Magnetic (info)
open NonGaussian (betaChi)
open Selection.Letter.Packet.Field.Plane
open UniqueCFT.Entropy.Kosaki (complex_lpMeas_le complex_reflection_fixed)
open scoped Topology ComplexInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {μ : FieldLaw 2} {z : Spacing → Spacing} {a : ℕ → Spacing}

abbrev planeSpace (μ : FieldLaw 2) := lpMeas ℂ ℂ zeroRecord 2 μ.toMeasure
abbrev space (μ : FieldLaw 2) := ↥(planeSpace μ)

instance complete (μ : FieldLaw 2) : CompleteSpace (space μ) := by
  let : Fact (zeroRecord ≤ inferInstanceAs (MeasurableSpace (Field 2))) := ⟨zeroRecord_le⟩
  exact inferInstanceAs (CompleteSpace ↥(lpMeas ℂ ℂ zeroRecord 2 μ.toMeasure))

abbrev vacuum (μ : FieldLaw 2) : space μ :=
  UniqueCFT.Entropy.Planar.vacuum zeroRecord μ.toMeasure

theorem norm_vacuum (μ : FieldLaw 2) : ‖vacuum μ‖ = 1 :=
  UniqueCFT.Entropy.Planar.norm_vacuum _ _

theorem vacuum_ae (μ : FieldLaw 2) : ⇑(vacuum μ).val =ᵐ[μ.toMeasure] fun _ => (1 : ℂ) :=
  UniqueCFT.Entropy.Planar.vacuum_ae _ _

abbrev futureSpace (μ : FieldLaw 2) := lpMeas ℂ ℂ (info future) 2 μ.toMeasure

def project (μ : FieldLaw 2) : Lp ℂ 2 μ.toMeasure →L[ℂ] space μ :=
  (planeSpace μ).orthogonalProjectionOnto

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

include hν hS ha hl hn

theorem fixed_complex (x : space μ) :
    Lp.compMeasurePreservingₗᵢ ℂ zeroMirror (mirror_preserving hν hS hl) x.val = x.val :=
  complex_reflection_fixed _ (fixed hν hS ha hl hn) x.property

theorem reflected_complex {x y : Lp ℂ 2 μ.toMeasure}
    (hx : x ∈ futureSpace μ) (hy : y ∈ futureSpace μ) :
    ⟪Lp.compMeasurePreservingₗᵢ ℂ zeroMirror (mirror_preserving hν hS hl) x,y⟫ =
      ⟪project μ x,project μ y⟫ :=
  (separation hν hS ha hl hn).reflected_complex _ (fixed hν hS ha hl hn)
    (fun _ hu => mem_lpMeas_iff_aestronglyMeasurable.mpr
      (Projection.pull_read _ zeroMirror_upper (mem_lpMeas_iff_aestronglyMeasurable.mp hu))) hx hy

theorem supported : planeSpace μ ≤ futureSpace μ :=
  complex_lpMeas_le ((common hν hS ha hl hn).symm.le.trans inf_le_left)

theorem onto_complex :
    Function.Surjective (fun x : futureSpace μ => project μ x.val) := by
  intro x
  refine ⟨⟨x.val,supported hν hS ha hl hn x.property⟩,Subtype.ext ?_⟩
  exact Submodule.starProjection_eq_self_iff.mpr x.property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane
end
