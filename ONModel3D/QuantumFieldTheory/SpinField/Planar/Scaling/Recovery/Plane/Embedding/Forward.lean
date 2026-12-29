module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Step.Markov

/-! All powers of the lattice time transfer on the magnetic vectors
are realized by translating the bulk reading and projecting back
to the single common time-zero record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding

open MeasureTheory Filter Submodule
open scoped ComplexInnerProductSpace

theorem sample_own {Ξ Ω : Type*} {I : MeasurableSpace Ω}
    [MeasurableSpace Ξ] [m : MeasurableSpace Ω]
    {ρ : Measure Ξ} {ν : Measure Ω} {s : Ξ → Ω}
    (hs : MeasurePreserving s ρ ν) (hi : I ≤ m) (x : Lp ℂ 2 ν) :
    sample hs hi (pull hs x) = (subspace ν hi).orthogonalProjectionOnto x := by
  apply ext_inner_right ℂ
  intro y
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact (ContinuousLinearMap.adjoint_inner_left
    (insert hs hi).toContinuousLinearMap y (pull hs x)).trans ((pull hs).inner_map_map x y.val)

open Critical Scaling Filter MeasureTheory Strong
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light.Ultra (sections vector inner_vector)
open scoped Topology ComplexInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

open QFTInfra.Foundation (Point)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Light.Plane (forward forward_pow timeTranslate)

def translation (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (v : Point 2) : space μ →L[ℂ] space μ :=
  (project μ).comp ((pull (stationary hν hS ha hl v)).toContinuousLinearMap.comp
    (planeSpace μ).subtypeL)

include hn in
theorem lift_shift {b : ℕ → Site} {v : Point 2}
    (hv : Tendsto (fun n => location (a n) (b n)) atTop (𝓝 v)) (x : space μ) :
    Tendsto (fun n => insert (r.mesh n) face_le
      ((subspace ν.toMeasure face_le).orthogonalProjectionOnto
        (pull (Thermal.Bond.shift_preserves hν (b n)) ((lattice r x).val n).val)))
      atTop (𝓝 (pull r.field (translation hν hS ha hl v x).val)) := by

  have ht := translated r hν hS ha hl hv (x := x.val)
    (u := fun n => ((lattice r x).val n).val) (lattice_limit r hν hS ha hl hn x)
  have hi := moving (J := ⟨zeroRecord,zeroRecord_le⟩) r (r.plane hν hS ha hl hn) ht
  simp only [sample_own] at hi
  exact hi

theorem time_position {m : ℕ → ℕ} {s : ℝ}
    (hs : Tendsto (fun n => (a n).val * (m n : ℝ)) atTop (𝓝 s)) :
    Tendsto (fun n => location (a n) (Pi.single 0 (m n : ℤ))) atTop
      (𝓝 (Pi.single 0 s)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  change Tendsto (fun n => (a n).val * (((Pi.single 0 (m n : ℤ) : Site) j) : ℝ))
    atTop (𝓝 ((Pi.single 0 s : Point 2) j))
  by_cases hj : j = 0
  · subst j
    simpa only [Pi.single_eq_same,Int.cast_natCast] using hs
  simp [Pi.single_eq_of_ne hj]

include hn in
theorem forward_limit {m : ℕ → ℕ} {s : ℝ}
    (hs : Tendsto (fun n => (a n).val * (m n : ℝ)) atTop (𝓝 s)) (x : space μ) :
    Tendsto (fun n => insert (r.mesh n) face_le
      ((forward hν ^ m n) ((lattice r x).val n))) atTop
      (𝓝 (pull r.field (translation hν hS ha hl (Pi.single 0 s) x).val)) := by
  simp only [forward_pow]
  exact lift_shift r hν hS ha hl hn (b := fun n => Pi.single 0 (m n : ℤ)) (time_position hs) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding
end
