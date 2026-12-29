module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Read
import Mathlib.Tactic.Ring

/-! Finite purity bounds the information cost of removing a subset
of the conditioning region by the corresponding seam fee. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Seam

open UniqueCFT.Entropy Finset

theorem reading_le_fee {n : ℕ} {X K S C : Finset Sweep.Site}
    (hX : X ⊆ Plane.layer n) (hK : K ⊆ Plane.layer n)
    (hS : S ⊆ Plane.layer n) (hC : C ⊆ Plane.layer n)
    (hSC : Disjoint S C) (hKSC : Disjoint K (S ∪ C)) (hXSC : Disjoint X (S ∪ C)) :
    Light.reading (Plane.record n ∅) X K (K ∪ S) ≤
      Arm.Opening.Finite.fee (Plane.record n ∅) S K C := by
  rw [Light.price_read n hS hC hSC]
  let E := Plane.layer n \ (S ∪ C)
  let F := Plane.record n ∅
  have hKE : K ⊆ E := subset_sdiff.mpr ⟨hK,hKSC⟩
  have hXE : X ⊆ E := subset_sdiff.mpr ⟨hX,hXSC⟩
  have hSE : Disjoint S E := disjoint_sdiff_self_right.mono_left subset_union_left
  have hmono : cmi F S K X ≤ cmi F S K E :=
    ((Plane.record_law n).submodular ∅ (empty_subset _)).cmi_mono (Subset.refl _) hXE hSE
  calc
    Light.reading F X K (K ∪ S) = cmi F X K S := by
      simp only [Light.reading,cmi,union_assoc]
      ring
    _ = cmi F S K X := cmi_symm F X K S
    _ ≤ cmi F S K E := hmono
    _ = Light.reading F S K E := by
      simp only [Light.reading,cmi,union_assoc,union_eq_right.mpr hKE]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Seam
end
