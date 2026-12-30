module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Mirror.Span.Core

/-! A projected smooth word has an exact representative by lattice predictions.
Uniform boundedness of these vectors follows from strong convergence on the coupling. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical Filter MeasureTheory NonGaussian
open Axis.Purity.Insert (Grid)
open Axis.MagneticNet (j_whole)
open Equator.Loop.Time
open Light.Ultra (sections vector)
open Light.Plane (family nested_le toWhole Whole)
open Planar.Recovery.Plane (Realization face_le project)
open Planar.Recovery.Plane.Embedding (insert moving pull sample_own j equal_vector lattice_limit subspace)
open Planar.Recovery.Plane.Sheet.Mirror.Time (observe)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open scoped Topology

variable {m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} (g : Grid hν U t)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    (r : Realization ρ ν.toMeasure g.Q π X (sample g))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))

local notation "J₀" => j r hν g.raw g.vanishing g.limit hn g.large (nested_le U hW) g.speed g.scale

theorem lifted (f : Fin m → SpinTest 2) {u : Lp ℂ 2 g.Q.toMeasure}
    (hu : ⇑u =ᵐ[g.Q.toMeasure] evaluate f) :
    ∃ ξ : sections (family ν), vector U ξ = toWhole hν hW g.tends (J₀ (project g.Q u)) ∧
      ∀ i hm hb, ξ.val i = observe ν (evaluate f ∘ sample g i) hm hb := by
  let x (i : ℕ) : Whole ν := (subspace ν.toMeasure face_le).orthogonalProjectionOnto
    ((sample_mem g f i).toLp _)
  have ht : Tendsto (fun i => insert (r.mesh i) face_le (x i)) atTop
      (𝓝 (pull r.field (project g.Q u).val)) := by
    have hl := moving (J := ⟨zeroRecord, zeroRecord_le⟩) r (r.plane hν g.raw g.vanishing g.limit hn)
      (coupled g r f hu)
    simp only [sample_own] at hl
    exact hl
  obtain ⟨C, hC⟩ := ht.norm.bddAbove_range
  have hb (i : ℕ) : ‖x i‖ ≤ C := by
    rw [← (insert (r.mesh i) face_le).norm_map]
    exact hC (Set.mem_range_self i)
  let ξ : sections (family ν) := ⟨x, C, hb⟩
  refine ⟨ξ, ?_, fun _ _ _ => rfl⟩
  refine Eq.trans ?_ (j_whole r hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale _).symm
  exact equal_vector r g.large ht (lattice_limit r hν g.raw g.vanishing g.limit hn _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
