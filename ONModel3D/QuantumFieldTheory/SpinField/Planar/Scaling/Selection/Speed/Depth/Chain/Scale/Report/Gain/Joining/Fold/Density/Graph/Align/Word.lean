module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Scale
import Mathlib.Tactic.Linarith

/-! Translate a complete list, with the same offset on each of its
letters. Repeated labels retain their multiplicities and their order
in the original observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

open Critical Network
open Network.Flow (Frame)
open Network.Flow.Mark (Leg Book resizeLeg)
open QFTInfra.Foundation (Point)
open Limb (lattice tied lettersAt origin)
open Contact (marks Words)
open Magnetic.Word.Geometry (Ready)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {j j' : ℕ} {i : ℤ}
    {t : F.Tone} {u : Words t} {ε : ℝ}

def displacement (t : F.Tone) (z₀ : Point 2) (j : ℕ) (i : ℤ) :=
  Collision.cell (Signal.step F j) (z₀ - F.period^i • origin t)

def mixed (b : Book κ) (t : F.Tone) (z z₀ : Point 2) (r : Spacing)
    (n j : ℕ) (i : ℤ) (u : Words t) :=
  u.toList.map (tied F b z z₀ (Signal.step F j) r n ∘
    resizeLeg (Flow.step F.period F.period_pos i) ∘ lettersAt b t)

def translated (b : Book κ) (t : F.Tone) (z z₀ : Point 2) (r : Spacing)
    (n j : ℕ) (i : ℤ) (u : Words t) :=
  (mixed b t z z₀ r n j i u).map (Reconcile.Shift.move (displacement t z₀ j i))

theorem letter (F : Frame κ) (b : Book κ) (z z₀ x : Point 2) (d r : Spacing)
    (n : ℕ) (a : Leg) :
    Nearby (lattice d x a) (Reconcile.Shift.move (Collision.cell d (z₀-x)) (tied F b z z₀ d r n a)) := by
  obtain ⟨he,hu⟩ := Limb.tied_error F b z z₀ d r n a
  refine ⟨he.symm,?_⟩
  unfold Reconcile.Shift.move
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Collision.cell d (z₀-x) +
    (lattice d z₀ a).1) _).trans ?_
  change _ + ‖(_ + _) - (Collision.cell d (z₀-x) + (tied F b z z₀ d r n a).1)‖ ≤ _
  rw [add_sub_add_left_eq_sub,norm_sub_rev (lattice d z₀ a).1]
  linarith only [hu,offset d x z₀ a]

theorem word (b : Book κ) (z z₀ : Point 2) (r : Spacing) (n : ℕ)
    (hi : (j':ℤ) = j+i) (hu : Ready ε t j' u) :
    List.Forall₂ Nearby (marks b t j' u) (translated b t z z₀ r n j i u) := by
  rw [marks,Short.code,translated,mixed,List.map_map,List.forall₂_map_left_iff,
    List.forall₂_map_right_iff,List.forall₂_same]
  intro a ha
  rw [← Limb.lattice_eq b _ _ _ (hu.safe.allowed _ (Multiset.mem_toList.mp ha)),scaled F hi]
  exact letter ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
end
