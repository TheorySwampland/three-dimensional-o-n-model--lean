module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Forward

/-! Negligible time shifts and conditional expectation on the moving plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet

open Critical Scaling Strong Filter MeasureTheory
open Recovery.Plane.Embedding
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open scoped Topology ComplexInnerProductSpace

open Selection.Letter.Packet.Field.Annulus (move_zero)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Light.Plane (timeTranslate)
variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

include hS ha hl in
theorem shrink {m : ℕ → ℤ}
    (hm : Tendsto (fun n => (m n : ℝ) * (a n).val) atTop (𝓝 0))
    {u : ℕ → Lp ℂ 2 ν.toMeasure} {x : Lp ℂ 2 μ.toMeasure}
    (hu : Tendsto (fun n => Embedding.pull (r.mesh n) (u n)) atTop
      (𝓝 (Embedding.pull r.field x))) :
    Tendsto (fun n => Embedding.pull (r.mesh n) (timeTranslate hν (m n) (u n))) atTop
      (𝓝 (Embedding.pull r.field x)) := by
  have ht : Tendsto (fun n => location (a n) (Pi.single 0 (m n))) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    change Tendsto (fun n => (a n).val * (((Pi.single 0 (m n) : Site) j) : ℝ))
      atTop (𝓝 (0 : ℝ))
    by_cases hj : j = 0
    · subst j
      simpa only [Pi.single_eq_same,mul_comm] using hm
    simp [Pi.single_eq_of_ne hj]
  have he : Embedding.pull (stationary hν hS ha hl 0) x = x := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving x (stationary hν hS ha hl 0)).trans
      (.of_forall fun ω => congrArg x (move_zero ω))
  have ht' := translated r hν hS ha hl ht hu
  rw [he] at ht'
  exact ht'

include hν hS ha hl hn in
theorem project_limit {u : ℕ → Lp ℂ 2 ν.toMeasure} {x : space μ}
    (hu : Tendsto (fun n => Embedding.pull (r.mesh n) (u n)) atTop
      (𝓝 (Embedding.pull r.field x.val))) :
    Tendsto (fun n => insert (r.mesh n) face_le
      ((subspace ν.toMeasure face_le).orthogonalProjectionOnto (u n))) atTop
      (𝓝 (Embedding.pull r.field x.val)) := by
  have ht := moving (J := ⟨zeroRecord,zeroRecord_le⟩) r (r.plane hν hS ha hl hn) hu
  simp only [sample_own] at ht
  rw [Submodule.starProjection_eq_self_iff.mpr x.property] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet
end
