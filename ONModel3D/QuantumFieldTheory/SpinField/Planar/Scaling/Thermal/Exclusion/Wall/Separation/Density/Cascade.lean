module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.AngularCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Deletions

/-! A family of angular patches may be removed in any order if the
information bound holds at each still admissible intermediate set.
The recorded sites at each step are exactly those that remain in
the auxiliary box after the deletion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open scoped Topology
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

variable {D S J I : Finset Site} {E : Set Site} {Z : Reading}
    {n m v w : ℕ} {C ε : ℝ}

def record (D I S : Finset Site) := (D ∩ I) \ S

def Erasable (Z : Reading) (C ε : ℝ) (D S : Finset Site) : Prop :=
  ∃ I : Finset Site, S ⊆ I ∧ DependsOn Z (I : Set Site)ᶜ ∧ PatchBound Z (rim I) C ∧
    Layer.cmi (freeState betaChi) (record D I S) S (rim I) ≤ ε^2/4

theorem Erasable.prepend (h : Erasable Z C ε D S) (he : 0 < ε)
    (hn : Deletions Z C ε E n ((D \ S : Finset Site) : Set Site)) :
    Deletions Z C ε E (n+1) (D : Set Site) := by
  obtain ⟨I,hi,hz,hb,hc⟩ := h
  have hd : Disjoint S (record D I S ∪ rim I) := by
    refine Finset.disjoint_left.mpr fun x hx h => ?_
    rcases Finset.mem_union.mp h with hj|hr
    · exact (Finset.mem_sdiff.mp hj).2 hx
    exact (rim_out I hr) (hi hx)
  have hx := LocalInfo.defect hd he hc
  rw [Finset.coe_sdiff] at hn
  refine Deletions.remove (Finset.coe_subset.mpr hi) ?_ ?_ ?_ hz hb hx hn
  · exact Finset.coe_subset.mpr (Finset.sdiff_subset.trans Finset.inter_subset_right)
  · intro x h
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp h
    exact ⟨(Finset.mem_inter.mp h₁).1,h₂⟩
  rintro x ⟨h₁,h₂⟩
  by_cases h : x ∈ S
  · exact .inl h
  exact .inr (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨h₁,h₂⟩,h⟩)

theorem cascade {α : Type} (bands : α → Site → Prop) (p : Finset Site → Prop)
    (he : 0 < ε)
    (step : ∀ D : Finset Site, p D → ∀ i : α, ∃ S : Finset Site,
      Erasable Z C ε D S ∧ p (D \ S) ∧ ∀ x ∈ D \ S, ¬ bands i x)
    (t : Finset α) (hd : p D)
    (finish : ∀ A : Finset Site, p A → (∀ i ∈ t, ∀ x ∈ A, ¬ bands i x) →
      Deletions Z C ε E n (A : Set Site)) :
    Deletions Z C ε E (t.card+n) (D : Set Site) := by
  classical
  induction t using Finset.induction generalizing D p with
  | empty =>
    rw [Finset.card_empty,zero_add]
    exact finish _ hd (fun _ hi => (Finset.notMem_empty _ hi).elim)
  | @insert i t hi ih =>
    obtain ⟨S,h₁,h₂,h₃⟩ := step D hd i
    rw [Finset.card_insert_of_notMem hi,add_right_comm]
    refine h₁.prepend he (ih (fun A => p A ∧ ∀ x ∈ A, ¬ bands i x) ?_ ⟨h₂,h₃⟩ ?_)
    · intro A ha j
      obtain ⟨B,hb,hc,hu⟩ := step A ha.1 j
      exact ⟨B,hb,⟨hc,fun x hx => ha.2 x (Finset.mem_sdiff.mp hx).1⟩,hu⟩
    intro A ha hz
    refine finish A ha.1 fun j hj => ?_
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ha.2
    exact hz j hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell
end
