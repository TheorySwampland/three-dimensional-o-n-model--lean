module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Definition

/-! A finite cylindrical product uses the union of its reading windows. Enlarging a support changes only the subtypes used to index the same spin tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Exterior.Cylinder

open Critical MeasureTheory Finset
open QFTInfra.Foundation (Point)
open scoped Classical BoundedContinuousFunction

variable {U V : Set (Point 2)} {X Y : Field 2 → ℝ}

private def restrictWindow {I J : Type} (e : I → J) : C((J → ℝ), I → ℝ) :=
  ⟨fun u => u ∘ e, continuous_pi fun i => continuous_apply (e i)⟩

theorem mono (h : Cylinder U X) (hu : U ⊆ V) : Cylinder V X := by
  obtain ⟨s,P,rfl⟩ := h
  let p : ↥s → Magnetic.Window V :=
    fun f => ⟨f.val.val,f.val.property.1,f.val.property.2.trans hu⟩
  let t := univ.image p
  let e : ↥s → ↥t := fun i => ⟨p i,mem_image_of_mem p (mem_univ i)⟩
  exact ⟨t,P.compContinuous (restrictWindow e),rfl⟩

theorem one (U : Set (Point 2)) : Cylinder U (1 : Field 2 → ℝ) :=
  ⟨∅,1,rfl⟩

theorem mul (h : Cylinder U X) (g : Cylinder U Y) : Cylinder U (X * Y) := by
  obtain ⟨s,P,rfl⟩ := h
  obtain ⟨t,Q,rfl⟩ := g
  let e : ↥s → ↥(s ∪ t) := fun i => ⟨i.val,mem_union.mpr (.inl i.property)⟩
  let f : ↥t → ↥(s ∪ t) := fun i => ⟨i.val,mem_union.mpr (.inr i.property)⟩
  exact ⟨s ∪ t,(P.compContinuous (restrictWindow e)) * (Q.compContinuous (restrictWindow f)),rfl⟩

theorem prod {ι : Type} (s : Finset ι) {f : ι → Field 2 → ℝ} (h : ∀ i ∈ s, Cylinder U (f i)) :
    Cylinder U (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    exact one U
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem prod_apply {ι : Type} (s : Finset ι) {f : ι → Field 2 → ℝ}
    (h : ∀ i ∈ s, Cylinder U (f i)) :
    Cylinder U (fun ω => ∏ i ∈ s, f i ω) := by
  simpa only [← Finset.prod_apply] using prod s h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Exterior.Cylinder
end
