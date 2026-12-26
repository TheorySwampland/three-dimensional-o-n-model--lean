module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Selection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Dense

/-! The same countable family of measurable readings controls both
directions of a return. Each direction uses the radial estimate along
its own ultrafilter of shifts. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample

open Critical.Interaction QFTInfra.Foundation
open Scaling (LatticeFamily)
open Scaling.Collision (UnitFn)
open Scaling.FirstZero.Orbit (Snapshot Cycle reading reading_basis_on)
open Scaling.FirstZero.Return (Tail)

theorem readings {ν : History.State} {S : LatticeFamily} {z : UnitFn} {F : Tail → FieldLaw 2}
    (h : ∀ U, Snapshot ν S z (F U) U) :
    ∃ B : ℕ → Tail → ℝ, (∀ k, @Measurable Tail ℝ (borel Tail) _ (B k)) ∧
      ∀ q : Cycle, (∀ k, Growth.Return.Reads q (B k)) →
        ∀ (k : ℕ) (x y : Point 2), x ≠ y →
          Growth.Return.Reads q (fun U => reading (F U) k x y) := by
  obtain ⟨B,hb,hread⟩ := reading_basis_on h
  refine ⟨B,hb,fun q hq k x y hxy => ?_⟩
  exact ⟨hread (v := q.down) (fun j => (hq j).inward) k x y hxy,
    hread (v := q.up) (fun j => (hq j).outward) k x y hxy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample
