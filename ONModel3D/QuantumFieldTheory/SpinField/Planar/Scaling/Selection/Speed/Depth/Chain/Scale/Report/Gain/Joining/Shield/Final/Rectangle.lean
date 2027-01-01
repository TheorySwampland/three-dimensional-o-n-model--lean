module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Divide

/-! Split the finite support convolution across two disjoint lists of possible sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final

open Finset
open scoped Classical

open Translation.Reversal (divide recover recurrence Regular marginal convolution pressure diagonal)

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]
    {t : ℂ} {a : Finset Site → ℂ}
    {X Y A B : Finset Site}

theorem members (hd : Disjoint X Y) (ha : A ⊆ X) (hb : B ⊆ Y) :
    (A ∪ B) ∩ X = A ∧ (A ∪ B) ∩ Y = B := by
  have h := Finset.disjoint_left.mp hd
  constructor
  · ext i
    simp only [mem_inter,mem_union]
    exact ⟨fun ⟨he,hx⟩ => he.resolve_right fun e => h hx (hb e),fun e => ⟨Or.inl e,ha e⟩⟩
  ext i
  simp only [mem_inter,mem_union]
  exact ⟨fun ⟨he,hy⟩ => he.resolve_left fun e => h (ha e) hy,fun e => ⟨Or.inr e,hb e⟩⟩

omit [Module ℂ G] in
theorem rectangle (hd : Disjoint X Y) (f : Finset Site → G) :
    ∑ Z ∈ (X ∪ Y).powerset, f Z = ∑ A ∈ X.powerset, ∑ B ∈ Y.powerset, f (A ∪ B) := by
  rw [← sum_product']
  symm
  refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun Z _ => (Z ∩ X,Z ∩ Y)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨A,B⟩ hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp ha) (mem_powerset.mp hb))
  · intro Z _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨A,B⟩ hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨hx,hy⟩ := members hd (mem_powerset.mp ha) (mem_powerset.mp hb)
    exact Prod.ext hx hy
  intro Z hZ
  exact (inter_union_distrib_left Z X Y).symm.trans (inter_eq_left.mpr (mem_powerset.mp hZ))

theorem covers (hd : Disjoint X Y) (ha : A ⊆ X) (hb : B ⊆ Y) :
    A ∪ B = X ∪ Y ↔ A = X ∧ B = Y := by
  obtain ⟨h₁,h₂⟩ := members hd ha hb
  obtain ⟨h₃,h₄⟩ := members hd (Subset.refl X) (Subset.refl Y)
  constructor
  · intro he
    rw [he,h₃] at h₁
    rw [he,h₄] at h₂
    exact ⟨h₁.symm,h₂.symm⟩
  rintro ⟨rfl,rfl⟩
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final
end
