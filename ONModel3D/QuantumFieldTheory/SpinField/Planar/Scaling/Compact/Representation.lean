module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.ConformalFieldTheory

/-! In the real two-point unit the comparison argument gives the compact
moment representation already for a single joint subsequential limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian NonGaussian.Pairing

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {M : MomentFamily 2} {K : Kernel 2}

theorem represents_of_wordBound (hb : WordBound μ) (hm : RepresentsMoments μ M)
    (hs : RepresentsSeparated M K) (hu : Stress.UnitCovariance μ Δ) :
    RepresentsCompactMoments μ K := by
  intro n l f hf
  refine integral_of_wordBound (Δ := Δ) hb hm hs ?_ ?_ l f hf
  · intro u v
    simpa only [powerKernel, ite_true] using (hu 0 0 u v).1
  · intro u v
    simpa only [powerKernel, ite_true] using! (hu 0 0 u v).2.2

/-- No uniqueness hypothesis on the mesh limit is needed. -/
theorem represents_of_limit {α : Type} {L : Filter α} [L.NeBot] {a : α → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit L (fun j => law ν S z (a j)) μ)
    (hm : RepresentsMoments μ M) (hs : RepresentsSeparated M K)
    (hu : Stress.UnitCovariance μ Δ) : RepresentsCompactMoments μ K :=
  represents_of_wordBound (WordBound.of_tendsto hl
    (Eventually.of_forall fun j => law_wordBound hν hS z (a j))) hm hs hu

theorem represents (h : Collision.Input ν S z μ Δ) (hm : RepresentsMoments μ M)
    (hs : RepresentsSeparated M K) (hu : Stress.UnitCovariance μ Δ) :
    RepresentsCompactMoments μ K :=
  represents_of_wordBound (wordBound h) hm hs hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
