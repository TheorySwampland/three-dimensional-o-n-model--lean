module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Pattern
public import UniqueCFT.Entropy.PlaneRestriction

/-! # The finite ring and exterior probability table -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label.Plane

open Matrix MeasureTheory UniqueCFT.Entropy

local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable {α : Type*} [DecidableEq α] (μ : ProbabilityMeasure (α → Bool))
    {s t S T : Finset α}

/-- Retain the left and right registers together with their own rings. -/
abbrev Row (s t S T : Finset α) :=
  (Pattern s × Pattern (S \ s)) × (Pattern t × Pattern (T \ t))

def rings (hs : s ⊆ S) (ht : t ⊆ T) : Pattern S × Pattern T ≃ Row s t S T :=
  (Mutual.subsetSplit hs).prodCongr (Mutual.subsetSplit ht)

/-- The spectator columns run over all sites in the finite exterior. -/
def array (D : Finset α) (hs : s ⊆ S) (ht : t ⊆ T) (hd : Disjoint S T) :
    Matrix (Row s t S T) (Pattern (D \ (S ∪ T))) ℝ :=
  .of fun x z => μ.toMeasure.real
    (cylinder ((split hd rfl).symm ((rings hs ht).symm x)) ∩ cylinder z)

theorem array_apply (D : Finset α) (hs : s ⊆ S) (ht : t ⊆ T) (hd : Disjoint S T)
    (x : Pattern s) (u : Pattern (S \ s)) (y : Pattern t) (v : Pattern (T \ t))
    (z : Pattern (D \ (S ∪ T))) :
    array μ D hs ht hd ((x,u),(y,v)) z = μ.toMeasure.real
      (((cylinder x ∩ cylinder u) ∩ (cylinder y ∩ cylinder v)) ∩ cylinder z) := by
  simp only [array, Matrix.of_apply, rings, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Prod.map, Mutual.subsetSplit, cylinder_split_symm]

theorem array_weight (D : Finset α) (hs : s ⊆ S) (ht : t ⊆ T) (hd : Disjoint S T)
    (hD : S ∪ T ⊆ D) (x : Row s t S T) (z : Pattern (D \ (S ∪ T))) :
    array μ D hs ht hd x z =
      UniqueCFT.Entropy.weight μ ((Loop.Time.Light.Wave.pattern hd hD).symm ((rings hs ht).symm x,z)) := by
  simp only [array, Matrix.of_apply, UniqueCFT.Entropy.weight, Loop.Time.Light.Wave.pattern,
    Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_symm, Equiv.refl_apply, cylinder_split_symm]

theorem array_nonneg (D : Finset α) (hs : s ⊆ S) (ht : t ⊆ T) (hd : Disjoint S T)
    (x : Row s t S T) (z : Pattern (D \ (S ∪ T))) : 0 ≤ array μ D hs ht hd x z :=
  measureReal_nonneg

theorem array_row (D : Finset α) (hs : s ⊆ S) (ht : t ⊆ T) (hd : Disjoint S T)
    (x : Row s t S T) :
    (∑ z, array μ D hs ht hd x z) =
      UniqueCFT.Entropy.weight μ ((split hd rfl).symm ((rings hs ht).symm x)) :=
  sum_inter_cylinder μ _ (measurableSet_cylinder _)

theorem array_column (D : Finset α) (hs : s ⊆ S) (ht : t ⊆ T) (hd : Disjoint S T)
    (z : Pattern (D \ (S ∪ T))) :
    (∑ x, array μ D hs ht hd x z) = UniqueCFT.Entropy.weight μ z := by
  let e := (rings hs ht).symm.trans (split hd rfl).symm
  change (∑ x, μ.toMeasure.real (cylinder (e x) ∩ cylinder z)) = _
  rw [e.sum_comp (fun y => μ.toMeasure.real (cylinder y ∩ cylinder z))]
  simp_rw [Set.inter_comm _ (cylinder z)]
  exact sum_inter_cylinder μ _ (measurableSet_cylinder _)

theorem array_total (D : Finset α) (hs : s ⊆ S) (ht : t ⊆ T) (hd : Disjoint S T) :
    (∑ z, ∑ x, array μ D hs ht hd x z) = 1 := by
  simp_rw [array_column]
  exact sum_weight μ _

theorem array_total_rows (D : Finset α) (hs : s ⊆ S) (ht : t ⊆ T) (hd : Disjoint S T) :
    (∑ x, ∑ z, array μ D hs ht hd x z) = 1 :=
  Finset.sum_comm.trans (array_total μ D hs ht hd)

theorem sqrt_array (D : Finset α) (hs : s ⊆ S) (ht : t ⊆ T) (hd : Disjoint S T) :
    (array μ D hs ht hd).map Real.sqrt =
      (Loop.Time.Light.Wave.array μ D hd).submatrix (rings hs ht).symm id :=
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label.Plane
end
