module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Factor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Grid.Section.Block
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling

/-! # Conditional independence at a magnetic weak limit -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation

open MeasureTheory Filter
open Critical Scaling NonGaussian QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {U V W F G : Set (Point 2)}

theorem Separates.of_closed (hF : IsClosed F) (hG : IsClosed G) (hd : Disjoint F G)
    (he : Wᶜ = F ∪ G) (hu : U ⊆ F) (hv : V ⊆ G) : Separates W U V := by
  intro A B _ hA _ hB
  exact .of_forall fun M => Grid.Section.blocks hF hG hd he (hA.trans hu) (hB.trans hv) (M : ℝ)

/-- Given the field in a separating open set, the two regional magnetic
observations are conditionally independent. -/
theorem conditional (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hW : IsOpen W) (hu : Disjoint U W) (hv : Disjoint V W) (hs : Separates W U V) :
    Conditional μ U V W := by
  obtain ⟨ρ,hρ,π,G,hp,hl,hG,hg,ht⟩ := Block.Coupling.exists_coupling hS h
  exact coupled hν hS ha h hμ hp hl hG hg ht hW hu hv hs

/-- The two regions can be any subsets of the disjoint closed pieces
of the complement of the observation. -/
theorem of_closed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hF : IsClosed F) (hG : IsClosed G) (hd : Disjoint F G)
    (he : Wᶜ = F ∪ G) (hu : U ⊆ F) (hv : V ⊆ G) :
    Conditional μ U V W := by
  have hW : IsOpen W := by rw [← isClosed_compl_iff,he]; exact hF.union hG
  have hd' : Disjoint (F ∪ G) W := by rw [← he]; exact disjoint_compl_left
  exact conditional hν hS ha h hμ hW (hd'.mono_left (hu.trans Set.subset_union_left))
    (hd'.mono_left (hv.trans Set.subset_union_right)) (Separates.of_closed hF hG hd he hu hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation
