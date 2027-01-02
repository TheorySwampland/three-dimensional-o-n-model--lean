module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition.Regroup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Factor.Touch
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Change from the disjoint pair of an initial support and additional sites to their union with the additional sites distinguished. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar.Interaction.Boundary

open Finset
open Joining.Precision.Partition (free free_disjoint)
open Shield.Frontier.Letter (Attached)
open scoped Classical

variable {N : Site → Finset Site} {X Y Z L A B C D U W : Finset Site} {m n : ℕ}

def limited (Y : Finset Site) (n : ℕ) := Y.powerset.filter fun A => A.card ≤ n

theorem mem_limited : A ∈ limited Y n ↔ A ⊆ Y ∧ A.card ≤ n := by
  rw [limited,mem_filter,mem_powerset]

theorem remove_new (h : A ⊆ W \ B) : (B ∪ A) \ A = B := by
  ext i
  rw [mem_sdiff,mem_union]
  exact ⟨fun h => h.1.resolve_right h.2,
    fun hi => ⟨Or.inl hi,fun ha => (mem_sdiff.mp (h ha)).2 hi⟩⟩

theorem disjoint_sum (W : Finset Site) (n : ℕ) (f : Finset Site → Finset Site → ℝ) :
    (∑ B ∈ W.powerset, ∑ A ∈ limited (W \ B) n, f B A) =
      ∑ Y ∈ W.powerset, ∑ A ∈ limited Y n, f (Y \ A) A := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij (fun p _ => ⟨p.1 ∪ p.2,p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨B,A⟩ hp
    obtain ⟨hb,ha⟩ := mem_sigma.mp hp
    obtain ⟨hx,hk⟩ := mem_limited.mp ha
    exact mem_sigma.mpr ⟨mem_powerset.mpr
      (union_subset (mem_powerset.mp hb) (hx.trans sdiff_subset)),
      mem_limited.mpr ⟨subset_union_right,hk⟩⟩
  · rintro ⟨B,A⟩ hp ⟨C,D⟩ hq he
    have h₁ : A = D := congrArg (fun p : Σ _ : Finset Site, Finset Site => p.2) he
    subst D
    have h₂ : B ∪ A = C ∪ A := congrArg Sigma.fst he
    have h₃ : B = C := (remove_new (mem_limited.mp (mem_sigma.mp hp).2).1).symm.trans
      ((congrArg (· \ A) h₂).trans (remove_new (mem_limited.mp (mem_sigma.mp hq).2).1))
    rw [h₃]
  · rintro ⟨Y,A⟩ hp
    obtain ⟨hy,ha⟩ := mem_sigma.mp hp
    obtain ⟨hx,hk⟩ := mem_limited.mp ha
    have hY : Y ⊆ W := mem_powerset.mp hy
    have he : A ⊆ W \ (Y \ A) := fun _ hi =>
      mem_sdiff.mpr ⟨hY (hx hi),fun h => (mem_sdiff.mp h).2 hi⟩
    refine ⟨⟨Y \ A,A⟩,mem_sigma.mpr ⟨mem_powerset.mpr (sdiff_subset.trans hY),
      mem_limited.mpr ⟨he,hk⟩⟩,?_⟩
    change (⟨(Y \ A) ∪ A,A⟩ : Σ _ : Finset Site, Finset Site) = ⟨Y,A⟩
    rw [sdiff_union_of_subset hx]
  · rintro ⟨B,A⟩ hp
    change f B A = f ((B ∪ A) \ A) A
    rw [remove_new (mem_limited.mp (mem_sigma.mp hp).2).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar.Interaction.Boundary
end
