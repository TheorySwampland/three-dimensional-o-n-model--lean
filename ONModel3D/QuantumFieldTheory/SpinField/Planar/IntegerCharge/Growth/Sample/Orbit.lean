module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Coordinate

/-! The same two returns work simultaneously for the law, all
two-centre collisions and any additional countable family of
measurable observations chosen before the return. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample

open Filter Scaling QFTInfra.Foundation
open Scaling.FirstZero.Orbit (Cycle reading Snapshot)
open Scaling.FirstZero.Return (Tail)
open Scaling.Collision (UnitFn)
open scoped Topology

structure Orbit (E : Set ℕ) (F : Tail → FieldLaw 2) (q : Cycle) : Prop where
  visits : Return.Visits E q
  laws : Return.Carries F q
  moments : ∀ (k : ℕ) (x y : Point 2), x ≠ y →
    Return.Reads q (fun U => reading (F U) k x y)

variable {ν : History.State} {S : LatticeFamily} {z : UnitFn}
  {F : Tail → FieldLaw 2} {E : Set ℕ}

theorem orbit (h : ∀ U, Snapshot ν S z (F U) U) (hd : Return.Dense E)
    {ι : Type} [Countable ι] (D : ι → Tail → ℝ)
    (hD : ∀ k, @Measurable Tail ℝ (borel Tail) _ (D k)) :
    ∃ q, Orbit E F q ∧ ∀ k, Return.Reads q (D k) := by
  obtain ⟨B,hb,hsep⟩ := coordinate h
  obtain ⟨A,ha,hread⟩ := readings h
  let G : ℕ ⊕ ℕ ⊕ ι → Tail → ℝ := Sum.elim B (Sum.elim A D)
  have hg : ∀ k, @Measurable Tail ℝ (borel Tail) _ (G k) := by
    rintro (k | k | k)
    · exact (hb k).borel_measurable
    · exact ha k
    exact hD k
  obtain ⟨q,hq,hg⟩ := Return.selection hd G hg
  have hr (k) : Return.Reads q (B k) := hg (.inl k)
  refine ⟨q,⟨hq,⟨?_,?_⟩,hread q (fun k => hg (.inr (.inl k)))⟩,fun k => hg (.inr (.inr k))⟩
  · exact Return.repeats hb hsep fun k => (hr k).inward
  exact Return.repeats hb hsep fun k => (hr k).outward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample
