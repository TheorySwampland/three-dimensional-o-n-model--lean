module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Weight

/-! One common reflection for the surviving wall and every cluster
touching its rim. Different crossing clusters can be assigned that
same reflection because the missing-sign record gives all of their
front contacts the same sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Gap
open Arm (BondState connected)
open XY.Current (internalBonds mem_internal)
open Colour (Leg)
open scoped Classical

variable {A U V : Finset Site} {J : LatticeBond → ℝ} {w : BondState A}
  {σ : SpinConfiguration 2} {i : Fin 2} {k : Leg} {x y z : Site} {q : Site → Site}

structure Grouping (w : BondState A) (i : Fin 2) (U V : Finset Site)
    (q : Site → Site) (z : Site) : Prop where
  common : z ∈ A
  maps : ∀ x, q x ∈ A
  far : ∀ x, x ∉ A → q x = z
  rim : ∀ x ∈ V, q x = z
  linked : ∀ x ∈ A, ∀ y ∈ A, connected w i x y → q x = q y
  front : ∀ x ∈ U, connected w i x (q x) ∨
    x ∈ contacts w i U V ∧ q x ∈ contacts w i U V

theorem grouping (ha : A.Nonempty) (hu : U ⊆ A)
    (w : BondState A) (i : Fin 2) : ∃ q z, Grouping w i U V q z := by
  let C := contacts w i U V
  let z := if h : C.Nonempty then h.choose else ha.choose
  have hz : z ∈ A := by
    unfold z
    split
    · rename_i h
      exact hu (mem_contacts.mp h.choose_spec).1
    · exact ha.choose_spec
  have hz' (h : C.Nonempty) : z ∈ C := by
    rw [show z = h.choose from dite_eq_left h]
    exact h.choose_spec
  let L (x : Site) : Set Site := {y | y ∈ A ∧ connected w i x y}
  let pick (D : Set Site) := if h : D.Nonempty then h.choose else z
  let q (x : Site) := if x ∈ A ∧ ¬ ∃ y ∈ V, connected w i x y then pick (L x) else z
  have hL (x) (hx : x ∈ A) : pick (L x) ∈ L x := by
    have h : (L x).Nonempty := ⟨x, hx, Arm.Band.refl _ _ _⟩
    unfold pick
    rw [dite_eq_left h]
    exact h.choose_spec
  refine ⟨q, z, hz, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold q
    split
    · rename_i h
      exact (hL x h.1).1
    · exact hz
  · intro x hx
    exact ite_eq_right (fun h => hx h.1)
  · intro x hx
    exact ite_eq_right (fun h => h.2 ⟨x, hx, Arm.Band.refl _ _ _⟩)
  · intro x hx y hy hxy
    have h₁ : L x = L y := by
      ext a
      exact and_congr_right' ⟨Arm.Band.trans (Arm.Band.symm hxy), Arm.Band.trans hxy⟩
    have h₂ : (∃ a ∈ V, connected w i x a) ↔ (∃ a ∈ V, connected w i y a) :=
      ⟨fun ⟨a, h, hl⟩ => ⟨a,h,Arm.Band.trans (Arm.Band.symm hxy) hl⟩,
       fun ⟨a, h, hl⟩ => ⟨a,h,Arm.Band.trans hxy hl⟩⟩
    simp only [q, hx, hy, true_and, h₁, h₂]
  · intro x hx
    by_cases he : ∃ y ∈ V, connected w i x y
    · have hm : x ∈ contacts w i U V := mem_contacts.mpr ⟨hx, he⟩
      have hq : q x = z := ite_eq_right fun h => h.2 he
      exact Or.inr ⟨hm, hq.symm ▸ hz' ⟨x, hm⟩⟩
    · exact Or.inl (by simpa only [q, ite_eq_left (And.intro (hu hx) he)] using (hL x (hu hx)).2)

theorem Grouping.contact (h : Grouping w i U V q z) (hu : U ⊆ A) (hv : V ⊆ A)
    (hx : x ∈ contacts w i U V) : q x = z := by
  obtain ⟨hx, y, hy, he⟩ := mem_contacts.mp hx
  exact (h.linked x (hu hx) y (hv hy) he).trans (h.rim y hy)

/-- At every front contact the actual sampled sign agrees with the
sign at its representative, for either orientation of the readout. -/
theorem Grouping.same (h : Grouping w k.1 U V q z) (hd : Disjoint U V)
    (hp : portion J w k U V σ ≠ 0) (x : Site) (hx : x ∈ U) (b : Bool) :
    Bond.signed (k.1,b) x σ ↔ Bond.signed (k.1,b) (q x) σ := by
  have ha : Absent w k U V σ := by
    by_contra hn
    exact hp (ite_eq_right hn)
  have hw : likelihood J w σ ≠ 0 := by rwa [portion, ite_eq_left ha] at hp
  rcases h.front x hx with hxy | ⟨hx', hy'⟩
  · exact linked_sign hw hxy
  have hsign (v : Site) (hv : v ∈ contacts w k.1 U V) :
      Bond.signed (k.1,b) v σ ↔ b ≠ k.2 := by
    have hn := ha v hv
    have hne := contact_ne_zero hd hw hv
    rcases lt_or_gt_of_ne hne with ht | ht
    · have hk : k.2 = true := by
        cases h : k.2
        · exact (hn (by simp [Bond.signed, h, ht])).elim
        · rfl
      cases b <;> simp [Bond.signed, hk, ht, ht.not_gt]
    · have hk : k.2 = false := by
        cases h : k.2
        · rfl
        · exact (hn (by simp [Bond.signed, h, ht])).elim
      cases b <;> simp [Bond.signed, hk, ht, ht.not_gt]
  exact (hsign x hx').trans (hsign (q x) hy').symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single
end
