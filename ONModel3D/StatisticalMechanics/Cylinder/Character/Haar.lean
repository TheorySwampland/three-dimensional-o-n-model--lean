module

public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Group
public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Definition
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! Normalized Haar measures for both the full internal group and
the stabilizer of the first coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

open TopologicalSpace Restriction

theorem closed_stabilizer (N : ℕ+) : IsClosed (H N : Set (GroupO N)) := by
  have h : (H N : Set (GroupO N)) =
      ⋂ i : Fin N, {g : GroupO N | g.val i 0 = if i = 0 then 1 else 0} := by
    ext g
    rw [Set.mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun i => isClosed_eq (Degree.continuous_coordinate i 0) continuous_const

instance compact_stabilizer (N : ℕ+) : CompactSpace (H N) :=
  isCompact_iff_compactSpace.mp (closed_stabilizer N).isCompact

instance secondCountable_stabilizer (N : ℕ+) : SecondCountableTopology (H N) :=
  Subtype.secondCountableTopology (H N : Set (GroupO N))

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

def haar : Measure G := Measure.haarMeasure ⊤

instance probability : IsProbabilityMeasure (haar G) :=
  ⟨by simpa only [haar,PositiveCompacts.coe_top] using
    (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts G)))⟩

instance isHaar : Measure.IsHaarMeasure (haar G) :=
  Measure.isHaarMeasure_haarMeasure (⊤ : PositiveCompacts G)

theorem conjugation (g : G) : MeasurePreserving (fun x => g * x * g⁻¹) (haar G) (haar G) := by
  exact MonoidHom.measurePreserving (f := (MulAut.conj g).toMonoidHom)
    (show Continuous fun x => g * x * g⁻¹ by fun_prop) (MulAut.conj g).surjective rfl

instance right : Measure.IsMulRightInvariant (haar G) := by
  refine ⟨fun g => ?_⟩
  have h := (measurePreserving_mul_left (haar G) g).comp (conjugation G g⁻¹)
  simpa only [Function.comp_def, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul] using h.map_eq

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character
end
