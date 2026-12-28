module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored.View

/-! Group all components which miss the rim for one common reflection.
Each component meeting the rim keeps its own representative. The
globally reflected pair of readings is then invariant under every
reflection of the groups. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed.Gap
open Arm (BondState connected)
open Bond (Sample)
open scoped Classical Topology
open Single (Layout Grouping Front contacts mem_contacts grouping Absent read)
open XY.Current (internalBonds mem_internal)
open Arm.Uncolored (reflect flip even)
variable {A Ω : Finset Site} {w : BondState A} {i : Fin 2} {q : Site → Site} {z : Site}

def edge (A : Finset Site) : Finset Site := A.filter fun x => x ∈ Bond.rim A

def free (w : BondState A) (i : Fin 2) : Finset Site := A.filter fun x => ¬ touches w i x

theorem edge_subset (A : Finset Site) : edge A ⊆ A := Finset.filter_subset _ _

theorem edge_touches (w : BondState A) (i : Fin 2) {x : Site} (hx : x ∈ edge A) :
    touches w i x := ⟨x,(Finset.mem_filter.mp hx).2,Arm.Band.refl _ _ _⟩

theorem layout (w : BondState A) (i : Fin 2) : Layout A A (edge A) (free w i) := by
  refine ⟨Finset.Subset.refl _,edge_subset _,Finset.filter_subset _ _,?_,
    fun _ hm hn => (hn hm).elim⟩
  exact Finset.disjoint_left.mpr fun _ hv hh =>
    (Finset.mem_filter.mp hh).2 (edge_touches w i hv)

theorem front (A Ω : Finset Site) : Front Ω A (edge A) := by
  intro f _ hn
  exact ⟨fun hx => Finset.mem_filter.mpr
    ⟨hx,hx,f,Or.inl ⟨rfl,fun hy => hn ⟨hx,hy⟩⟩⟩,
    fun hy => Finset.mem_filter.mpr ⟨hy,hy,f,Or.inr ⟨rfl,fun hx => hn ⟨hx,hy⟩⟩⟩⟩

theorem absent (w : BondState A) (i : Fin 2) (σ : SpinConfiguration 2) :
    Absent w (i,false) (edge A) (free w i) σ := by
  intro x hx
  obtain ⟨hu,y,hv,hxy⟩ := mem_contacts.mp hx
  exact ((Finset.mem_filter.mp hv).2 ⟨x,(Finset.mem_filter.mp hu).2,Arm.Band.symm hxy⟩).elim

theorem fold_read (w : BondState A) (i : Fin 2) (a b : ↥Ω → Circle) (x : ↥Ω)
    (he : a x = b x ∨ touches w i x.val ∧ a x = (b x)⁻¹) :
    fold w i (read i a) x.val = fold w i (read i b) x.val := by
  have hh (j : Fin 2) :
      (fold w i (read i a) x.val).val j = (fold w i (read i b) x.val).val j := by
    rw [fold_coord,fold_coord]
    rcases he with he | ⟨ht,he⟩
    · rw [Single.read_eq a b x i he]
    · rw [Single.read_eq a b⁻¹ x i he, Single.read_global]
      by_cases hj : j = i <;> simp [hj,ht]
  exact Subtype.ext (PiLp.ext hh)

theorem stable (g : Grouping w i (edge A) (free w i) q z) (ha : A ⊆ Ω)
    {H : SpinConfiguration 2 → ℝ} (hd : DependsOn H (A : Set Site))
    (a : ↥Ω → Circle) (r : ↥Ω → Bool) :
    let T (u : ↥Ω → Circle) := H (fold w i (read i u))
    even T (flip (g.lift ha) r a) = even T a := by
  intro T
  let b := flip (g.lift ha) r a
  let c : ↥Ω := ⟨z,ha g.common⟩
  have same (x : ↥Ω) (hx : x.val ∈ A) (hn : ¬ touches w i x.val) :
      g.lift ha x = c := Subtype.ext (g.rim _ (Finset.mem_filter.mpr ⟨hx,hn⟩))
  have hu (u v : ↥Ω → Circle)
      (he : ∀ x : ↥Ω, x.val ∈ A → u x = v x ∨ touches w i x.val ∧ u x = (v x)⁻¹) :
      even T u = even T v := by
    have eq₁ : T u = T v := hd fun x hx => fold_read _ _ u v ⟨x,ha hx⟩ (he _ hx)
    have eq₂ : T u⁻¹ = T v⁻¹ := by
      apply hd
      intro x hx
      apply fold_read _ _ _ _ ⟨x,ha hx⟩
      rcases he ⟨x,ha hx⟩ hx with h | ⟨ht,h⟩
      · exact Or.inl (congrArg Inv.inv h)
      · exact Or.inr ⟨ht,congrArg Inv.inv h⟩
    exact congrArg₂ (· + ·) eq₁ eq₂
  cases hc : r c
  · have hh : even T b = even T a⁻¹ := by
      apply hu
      intro x hx
      change reflect (r (g.lift ha x)) (a x) = _ ∨ _
      cases hr : r (g.lift ha x)
      · exact Or.inl rfl
      · refine Or.inr ⟨?_,?_⟩
        · by_contra hn
          rw [same x hx hn,hc] at hr
          contradiction
        · change reflect _ _ = _
          rw [hr,Pi.inv_apply,inv_inv]
          rfl
    rw [hh, even, even, inv_inv, add_comm]
  · apply hu b a
    intro x hx
    change reflect (r (g.lift ha x)) (a x) = _ ∨ _
    cases hr : r (g.lift ha x)
    · refine Or.inr ⟨?_,?_⟩
      · by_contra hn
        rw [same x hx hn,hc] at hr
        contradiction
      · change reflect _ _ = _
        rw [hr]
        rfl
    · exact Or.inl rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored
end
