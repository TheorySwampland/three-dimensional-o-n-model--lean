module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Definition

/-!
# Revealing a rectangular cover

Overlap contributes no new spin. The next record is obtained by
adjoining a whole rectangle to the previous record.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read information)
open scoped ENNReal Topology


namespace Ramp

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m s : ℕ} {A : ℝ}

theorem split (ν : ProbabilityMeasure (SpinConfiguration 2)) (J B P Q : Finset Site) :
    cmi ν J (B ∪ P) Q = cmi ν J (B \ J) Q + cmi ν (B ∪ J) P Q := by
  unfold cmi
  rw [show J ∪ (B \ J) = B ∪ J by ext; grind,
      show J ∪ (B ∪ P) = (B ∪ J) ∪ P by ext; grind]
  ring

theorem cover_bound
    (h : ∀ (c : Site) (K : Finset (Site × Site)), K.card ≤ m →
      ∀ P Q : Finset Site, P ⊆ move c (box s) → Disjoint Q (move c (box (2*s))) →
        Disjoint P (K.biUnion rect) → Disjoint Q (K.biUnion rect) →
        cmi ν (K.biUnion rect) P Q ≤ A)
    (Q : Finset Site) (I K : Finset (Site × Site)) (hc : K.card + I.card ≤ m)
    (hI : Disjoint Q (I.biUnion rect)) (hK : Disjoint Q (K.biUnion rect))
    (hs : ∀ e ∈ I, ∃ c : Site, rect e ⊆ move c (box s) ∧ Disjoint Q (move c (box (2*s)))) :
    cmi ν (K.biUnion rect) (I.biUnion rect) Q ≤ I.card * A := by
  induction I using Finset.induction_on generalizing K with
  | empty => simp [cmi]
  | @insert e I he ih =>
    obtain ⟨c, hp, hq⟩ := hs e (Finset.mem_insert_self _ _)
    rw [Finset.card_insert_of_notMem he] at hc ⊢
    rw [Finset.biUnion_insert, Finset.disjoint_union_right] at hI
    have hk : (insert e K).card + I.card ≤ m := by
      have := Finset.card_insert_le e K
      omega
    have hd : Disjoint Q ((insert e K).biUnion rect) := by
      rw [Finset.biUnion_insert, Finset.disjoint_union_right]
      exact ⟨hI.1, hK⟩
    have hu := ih (insert e K) hk hI.2 hd (fun i hi => hs i (Finset.mem_insert_of_mem hi))
    rw [Finset.biUnion_insert] at hu
    have hb := h c K (by omega) (rect e \ K.biUnion rect) Q
      (Finset.sdiff_subset.trans hp) hq (Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2) hK
    rw [Finset.biUnion_insert, split, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ A]
    exact add_le_add hb hu

end Ramp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer
end
