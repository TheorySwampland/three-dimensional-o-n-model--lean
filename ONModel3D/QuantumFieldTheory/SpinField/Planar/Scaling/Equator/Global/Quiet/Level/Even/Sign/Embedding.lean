module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Sign.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Sign.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Translate

/-! Reverse the lattice and limiting fields on the same coupling. Relocation of the approximating vectors identifies the action of the physical sign symmetry on the magnetic space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open Loop.Time
open Recovery.Strong.Mesh (field)
open Recovery.Plane (Realization space face_le)
open Recovery.Plane.Embedding (lattice lattice_limit pull composed relocate equal_vector whole
  whole_apply j j_realize)
open Light.Plane (toWhole nested_le)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

omit [IsProbabilityMeasure ρ] in
include r hν hS hl in
theorem reversed :
    Realization ρ ν.toMeasure Q (fun n => reversal ∘ π n) (antipode ∘ G)
      (fun n => field S z (a n)) := by
  refine ⟨fun n => (preserving hν).comp (r.mesh n),(keeps hν hS hl).preserving.comp r.field,
    r.measurable,fun f => ?_⟩
  simp only [Function.comp_apply,field_map hS]
  have h := r.limit (-f)
  simp only [map_neg] at h
  exact h

theorem whole_map (x : space Q) :
    motion hν U (whole r hν hS ha hl hn hu x) =
      whole r hν hS ha hl hn hu ((keeps hν hS hl).act x) := by
  rw [whole_apply,motion_vector,whole_apply]
  refine equal_vector r hu ?_ (lattice_limit r hν hS ha hl hn _)
  change Tendsto (fun n => pull (r.mesh n) (pull (preserving hν) ((lattice r x).val n).val))
    atTop (𝓝 (pull r.field (pull (keeps hν hS hl).preserving x.val)))
  simp only [composed]
  exact relocate r (reversed r hν hS hl) (u := fun n => ((lattice r x).val n).val)
    (x := x.val) (lattice_limit r hν hS ha hl hn x)

theorem toWhole_j (x : space Q) :
    toWhole hν hW (ht.mono_left hu) (j r hν hS ha hl hn hu (nested_le U hW) ht he x) =
      whole r hν hS ha hl hn hu x := by
  apply (Light.Plane.embed hν (nested_le U hW)).injective
  rw [Light.Plane.embed_toWhole,j_realize]
  rfl

theorem embedded (x : space Q) :
    shift hν hW (ht.mono_left hu) (j r hν hS ha hl hn hu (nested_le U hW) ht he x) =
      j r hν hS ha hl hn hu (nested_le U hW) ht he ((keeps hν hS hl).act x) := by
  apply (toWhole hν hW (ht.mono_left hu)).injective
  rw [embed_shift,toWhole_j,toWhole_j,whole_map]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign
