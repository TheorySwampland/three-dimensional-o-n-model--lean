module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Relative.Disjoint

/-! Regroup the initial letters and new sites by the component attached to the local insertion. Sum the remote choices last, before taking any absolute value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar.Interaction.Boundary

open Finset
open Joining.Precision.Partition (free free_disjoint)
open Shield.Frontier.Letter (Attached)
open scoped Classical

variable {N : Site → Finset Site} {X Y Z L A B C D U W : Finset Site} {m n : ℕ}

def attachedSets (N : Site → Finset Site) (L W : Finset Site) :=
  W.powerset.filter (Attached N L)

theorem mem_attached : U ∈ attachedSets N L W ↔ U ⊆ W ∧ Attached N L U := by
  rw [attachedSets,mem_filter,mem_powerset]

theorem local_sites (hD : D ⊆ free N L W U) (hA : A ⊆ U) :
    (U ∪ D) \ A = U \ A ∪ D := by
  ext i
  simp only [mem_sdiff,mem_union]
  exact ⟨fun h => h.1.imp_left (fun h₁ => ⟨h₁,h.2⟩),
    fun h => h.elim (fun h₁ => ⟨Or.inl h₁.1,h₁.2⟩)
      (fun h₁ => ⟨Or.inr h₁,fun ha => disjoint_left.mp (free_disjoint hD) (hA ha) h₁⟩)⟩

theorem keep_core (hD : D ⊆ free N L W U) (n : ℕ)
    (f : Finset Site → Finset Site → ℝ)
    (hf : ∀ A ∈ limited (U ∪ D) n, ¬ A ⊆ U → f ((U ∪ D) \ A) A = 0) :
    (∑ A ∈ limited (U ∪ D) n, f ((U ∪ D) \ A) A) =
      ∑ A ∈ limited U n, f (U \ A ∪ D) A := by
  have h₁ : limited U n ⊆ limited (U ∪ D) n := by
    intro A ha
    obtain ⟨hx,hk⟩ := mem_limited.mp ha
    exact mem_limited.mpr ⟨hx.trans subset_union_left,hk⟩
  have h₂ (A : Finset Site) (ha : A ∈ limited (U ∪ D) n) (hu : A ∉ limited U n) :
      f ((U ∪ D) \ A) A = 0 :=
    hf A ha fun h => hu (mem_limited.mpr ⟨h,(mem_limited.mp ha).2⟩)
  refine (sum_subset h₁ h₂).symm.trans (sum_congr rfl fun A ha => ?_)
  rw [local_sites hD (mem_limited.mp ha).1]

theorem partition {I : Type} [d : DecidableEq I]
    (E : I → Finset I) (R S : Finset I) (f : Finset I → ℝ) :
    ∑ T ∈ S.powerset, f T =
      ∑ V ∈ S.powerset with Attached E R V,
        ∑ W ∈ (free E R S V).powerset, f (V ∪ W) := by
  have hd : d = Classical.typeDecidableEq I := Subsingleton.elim _ _
  rw [hd]
  exact Joining.Precision.Partition.regroup E R S f

theorem mem_free {I : Type} {E : I → Finset I} {R S V : Finset I} {x : I} :
    x ∈ free E R S V ↔ x ∈ S ∧ x ∉ R ∧ x ∉ V ∧ ∀ i ∈ V, x ∉ E i :=
  mem_filter

theorem regroup (N : Site → Finset Site) (L W : Finset Site) (n : ℕ)
    (f : Finset Site → Finset Site → ℝ)
    (hf : ∀ U ∈ attachedSets N L W, ∀ D ⊆ free N L W U,
      ∀ A ∈ limited (U ∪ D) n, ¬ A ⊆ U → f ((U ∪ D) \ A) A = 0) :
    (∑ B ∈ W.powerset, ∑ A ∈ limited (W \ B) n, f B A) =
      ∑ U ∈ attachedSets N L W, ∑ A ∈ limited U n,
        ∑ D ∈ (free N L W U).powerset, f (U \ A ∪ D) A := by
  rw [disjoint_sum,partition N L W]
  refine sum_congr rfl fun U hU => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun D hd => keep_core (mem_powerset.mp hd) n f
    (hf U hU _ (mem_powerset.mp hd))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar.Interaction.Boundary
end
