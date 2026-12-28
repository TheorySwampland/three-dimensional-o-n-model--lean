module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Variable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Collar

/-! Retain the two end records and exterior bonds when revealing the center of the punctured annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Band.Path Construction.WallGate
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal internal_mono)


structure Region where
  s : ℕ
  L : ℕ
  localSites : Finset Site
  ambient : Finset Site
  positive : 1 ≤ s
  large : 64 * s ≤ L
  bounded : localSites ⊆ box L
  ring : box L \ box (s - 1) ⊆ localSites
  included : localSites ⊆ ambient

abbrev A (r : Region) := r.localSites
abbrev D (r : Region) := r.ambient
abbrev S (r : Region) := A r ∩ box (2 * r.s)
abbrev T (r : Region) := A r \ box (r.L / 2 - 1)

variable {r : Region}

theorem sub (r : Region) : A r ⊆ D r := r.included

def includeSite (x : ↥(A r)) : ↥(D r) := ⟨x.val, sub r x.property⟩

def includeEdge (e : Bond (A r)) : Bond (D r) :=
  (e.1, ⟨e.2.val, internal_mono (sub r) e.2.property⟩)

private theorem inj_lift {A D : Finset Site} (h : A ⊆ D) :
    Function.Injective (fun e : Bond A =>
      ((e.1, ⟨e.2.val, internal_mono h e.2.property⟩) : Bond D)) := by
  intro a b he
  exact Prod.ext (congrArg (fun x : Bond D => x.1) he)
    (Subtype.ext (congrArg (fun x : Bond D => x.2.val) he))

theorem injective_edge (r : Region) : Function.Injective (@includeEdge r) :=
  inj_lift (sub r)

def restrict (τ : BondState (D r)) : BondState (A r) :=
  fun i e => τ i ⟨e.val, internal_mono (sub r) e.property⟩

def seen (r : Region) (x y : Site) : Prop :=
  retain r.s r.L x y ∨ x ∉ A r ∨ y ∉ A r

theorem seen_iff {x y : Site} (hx : x ∈ A r) (hy : y ∈ A r) :
    seen r x y ↔ retain r.s r.L x y := by
  unfold seen
  exact or_iff_left (not_or.mpr ⟨not_not.mpr hx, not_not.mpr hy⟩)

open Classical in
def saved (τ : BondState (D r)) : BondState (D r) :=
  fun i e => if seen r e.val.1 (target e.val) then τ i e else false

open Classical in
def free (τ : BondState (D r)) : Bond (A r) → Bool :=
  fun e => if retain r.s r.L e.2.val.1 (target e.2.val) then false
    else flat (restrict τ) e

/-- An unrestricted central table has its retained entries erased. -/
def Central (b : Bond (A r) → Bool) : Prop :=
  ∀ e, retain r.s r.L e.2.val.1 (target e.2.val) → b e = false

open Classical in
def combine (τ : BondState (D r)) (b : Bond (A r) → Bool) :
    BondState (D r) :=
  fun i e => if hr : e.val ∈ internalBonds (A r) then
      if retain r.s r.L e.val.1 (target e.val) then τ i e else b (i, ⟨e.val, hr⟩)
    else τ i e

variable (τ : BondState (D r)) (b : Bond (A r) → Bool)

theorem restrict_saved : restrict (saved τ) = record r.s r.L (restrict τ) := by
  funext i e
  obtain ⟨hx, hy⟩ := mem_internal.mp e.property
  by_cases h : retain r.s r.L e.val.1 (target e.val) <;>
    simp [restrict, saved, record, seen_iff hx hy, h]

theorem central_free : Central (free τ) := by
  intro e he
  simp [free, he]

theorem free_combine (hb : Central b) : free (combine τ b) = b := by
  funext e
  by_cases he : retain r.s r.L e.2.val.1 (target e.2.val)
  · simp [free, he, hb e he]
  · simp [free, he, flat, restrict, combine, e.2.property]

theorem saved_combine : saved (combine τ b) = saved τ := by
  funext i e
  by_cases he : e.val ∈ internalBonds (A r)
  · obtain ⟨hx, hy⟩ := mem_internal.mp he
    by_cases h : retain r.s r.L e.val.1 (target e.val) <;>
      simp [saved, combine, he, seen_iff hx hy, h]
  · simp [saved, combine, he]

theorem combine_free : combine τ (free τ) = τ := by
  funext i e
  by_cases he : e.val ∈ internalBonds (A r)
  · by_cases hr : retain r.s r.L e.val.1 (target e.val) <;>
      simp [combine, he, free, hr, flat, restrict]
  · simp [combine, he]

theorem combine_saved : combine (saved τ) b = combine τ b := by
  funext i e
  by_cases he : e.val ∈ internalBonds (A r)
  · by_cases hr : retain r.s r.L e.val.1 (target e.val) <;>
      simp [combine, he, saved, seen, hr]
  · have hseen : seen r e.val.1 (target e.val) := by
      by_contra hs
      exact he (mem_internal.mpr
        ⟨Classical.byContradiction fun h => hs (.inr (.inl h)), Classical.byContradiction fun h => hs (.inr (.inr h))⟩)
    simp [combine, he, saved, hseen]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge
end
