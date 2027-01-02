module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The annulus for the moved site lies inside the original leg field. A common center may therefore be used for all neighboring calibrations without adjoining any extra marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift

open Critical Reference TreeJet Real
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open TreeJet.Layout (diameter smallBox outer field)
open Relay.Positive (inner)
open Finset

variable {m j n₀ : ℕ} {ρ : Spacing} {u v : Signal.Mark}

theorem inner_diameter (ρ : Spacing) (u : Signal.Mark) :
    64*diameter (inner ρ) u ≤ diameter ρ u := by
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (Layout.diameter_le (inner ρ) u)
    (by norm_num : (0:ℝ) ≤ 64)).trans_eq ?_
  change 64*(ρ.val/64 * (u.2.1:ℝ)) = _
  ring

theorem Place.enclosed (h : Place m j n₀ (inner ρ) v)
    (hp : Layout.Placed m 1 j (diameter ρ u) u.1) (hv : Close m u v) :
    outer m j (diameter (inner ρ) v) v.1 ⊆ field m 1 ρ j u := by
  have he : diameter ρ u = diameter ρ v :=
    congrArg (fun a : ℕ => ⌊ρ.val * a⌋₊) (congrArg Prod.fst hv.1)
  have h₁ : 64*(diameter (inner ρ) v:ℝ) ≤ diameter ρ u := by
    rw [he]
    exact_mod_cast inner_diameter ρ v
  have h₂ : 32*(width m:ℝ) ≤ diameter (inner ρ) v := by
    exact_mod_cast (room_length h.room).2
  intro x hx
  have h₃ := (norm_sub_le_norm_sub_add_norm_sub x v.1 u.1).trans
    (add_le_add (h.room.limit hx) hv.symm.2)
  have h₄ := hp.room.within (x := x) (p := u.1) (by
    linarith only [h₁,h₂,h₃,Nat.cast_nonneg (α := ℝ) (width m)])
  unfold field
  exact Layout.coarse_mem.mpr
    (Critical.Cut.box_subset (Nat.div_le_self _ 2) (Layout.coarse_mem.mp h₄))

variable {ι : Type} {a b : ι → Signal.Mark}

structure Scene (m j n₀ : ℕ) (ρ : Spacing) (a : ι → Signal.Mark) : Prop where
  place : ∀ i, Place m j n₀ ρ (a i)
  apart : Pairwise fun i k =>
    Disjoint (outer m j (diameter ρ (a i)) (a i).1 : Set Site)
      (outer m j (diameter ρ (a k)) (a k).1 : Set Site)

/-- One geometric test controls all nearby words of the same length. -/
structure Margin (m j n₀ : ℕ) (ρ : Spacing) (a : ι → Signal.Mark) : Prop where
  large : 25*width m+1 ≤ j
  start : n₀ ≤ j
  narrow : (width m:ℝ)*ρ.val ≤ 1
  small : ∀ i, Layout.Placed m 1 j (diameter (inner ρ) (a i)) (a i).1
  big : ∀ i, Layout.Placed m 1 j (diameter ρ (a i)) (a i).1
  upper : ∀ i, (a i).2.1 ≤ width m * width m^j
  space : ∀ i, ‖(a i).1‖ + ((a i).2.1:ℝ) + 6*(width m:ℝ) ≤ smallBox m j
  apart : Pairwise fun i k => Disjoint (field m 1 ρ j (a i)) (field m 1 ρ j (a k))

theorem Margin.scene (h : Margin m j n₀ ρ a) (hb : ∀ i, Close m (a i) (b i)) :
    Scene m j n₀ (inner ρ) b := by
  have hp (i) := shift_place h.narrow h.large h.start (h.small i) (h.upper i) (h.space i) (hb i)
  refine ⟨hp,fun i l hil => Finset.disjoint_coe.mpr ((h.apart hil).mono
    ((hp i).enclosed (h.big i) (hb i)) ((hp l).enclosed (h.big l) (hb l)))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift
end
