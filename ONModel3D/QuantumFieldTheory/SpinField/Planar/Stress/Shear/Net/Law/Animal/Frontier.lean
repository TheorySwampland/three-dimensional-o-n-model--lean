module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Animal.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! A visited set containing the root has an edge to every nonempty
unvisited remainder of the exploration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Animal

open Critical NonGaussian MeasureTheory Filter

def vicinity (r : ℕ) (x : Site) := (box r).image (fun y => y+x)

theorem card_vicinity (r : ℕ) (x : Site) : (vicinity r x).card ≤ (box r).card :=
  Finset.card_image_le

theorem mem_vicinity {r : ℕ} {x y : Site} : y ∈ vicinity r x ↔ ‖y-x‖ ≤ r := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    rw [add_sub_cancel_right]
    exact mem_box_norm.mp hz
  · intro h
    exact Finset.mem_image.mpr ⟨y-x,mem_box_norm.mpr h,sub_add_cancel y x⟩

theorem self_mem (r : ℕ) (x : Site) : x ∈ vicinity r x := by
  simp [mem_vicinity]

theorem Rooted.touch {o : Site} {S : Finset Site} (h : Rooted o S) (U : Finset Site)
    (ho : o ∈ U) :
    Insert.insert o S ⊆ U ∨ ∃ v ∈ U, ∃ x ∈ Insert.insert o S, x ∉ U ∧ x ∈ vicinity 8 v := by
  induction h with
  | empty => exact Or.inl (by simpa using ho)
  | @insert v x S _ hv hd ih =>
    have hs : Insert.insert o S ⊆ Insert.insert o (Insert.insert x S) :=
      Finset.insert_subset_insert o (Finset.subset_insert _ _)
    rcases ih with h | ⟨a,ha,b,hb,hb',hd'⟩
    · by_cases hx : x ∈ U
      · exact Or.inl (Finset.insert_subset_iff.mpr
          ⟨ho,Finset.insert_subset_iff.mpr ⟨hx,(Finset.insert_subset_iff.mp h).2⟩⟩)
      have h8 : ‖x-v‖ ≤ ((8:ℕ):ℝ) := by norm_num; exact hd
      have hmem := (mem_vicinity (r := 8) (x := v) (y := x)).mpr h8
      exact Or.inr ⟨v,h hv,x,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),hx,hmem⟩
    · exact Or.inr ⟨a,ha,b,hs hb,hb',hd'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Animal
end
