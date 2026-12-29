module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Embedding

/-! Magnetic vectors represented on the actual infinite lattice plane.
The representative is linear on the entire space at each scale and
is exactly constant on the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding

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


def lattice : space μ →ₗ[ℂ] sections (Light.Plane.family ν) where
  toFun x := ⟨fun n => sample (r.mesh n) face_le (pull r.field x.val),
    ‖x‖,fun n => (sample_bound _ _ _).trans_eq ((pull r.field).norm_map x.val)⟩
  map_add' x y := Subtype.ext (funext fun n => by
    simp only [Submodule.coe_add, map_add, Pi.add_apply])
  map_smul' c x := Subtype.ext (funext fun n => by
    simp only [Submodule.coe_smul, map_smul, Pi.smul_apply, RingHom.id_apply])

omit [IsProbabilityMeasure ρ] in
theorem lattice_apply (x : space μ) (n : ℕ) :
    (lattice r x).val n = sample (r.mesh n) face_le (pull r.field x.val) := rfl

omit [IsProbabilityMeasure ρ] in
theorem lattice_vacuum : lattice r (vacuum μ) = Light.Plane.vacuum ν := by
  apply Subtype.ext
  funext n
  rw [lattice_apply]
  have he : pull r.field (vacuum μ).val =
      insert (r.mesh n) face_le ((Light.Plane.vacuum ν).val n) := by
    apply Lp.ext
    exact ((Lp.coeFn_compMeasurePreserving _ r.field).trans
      (r.field.quasiMeasurePreserving.ae_eq_comp (vacuum_ae μ))).trans
        (insert_vacuum (r.mesh n) face_le).symm
  rw [he,sample_left]

include hν hS ha hl hn

theorem lattice_limit (x : space μ) :
    Tendsto (fun n => insert (r.mesh n) face_le ((lattice r x).val n))
      atTop (𝓝 (pull r.field x.val)) :=
  limit_record (J := ⟨Selection.Letter.Packet.Field.Plane.zeroRecord,
    Selection.Letter.Packet.Field.Plane.zeroRecord_le⟩) r (r.plane hν hS ha hl hn) x

theorem lattice_inner (x y : space μ) :
    Tendsto (fun n => ⟪(lattice r x).val n,(lattice r y).val n⟫)
      atTop (𝓝 ⟪x,y⟫) := by
  have ht := (lattice_limit r hν hS ha hl hn x).inner (𝕜 := ℂ)
    (lattice_limit r hν hS ha hl hn y)
  simp only [LinearIsometry.inner_map_map] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding
end
