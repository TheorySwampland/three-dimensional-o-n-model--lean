module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Offset.Letter

/-! The whole observation is translated together. Only marks
registered to the inserted arm receive the extra change of center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align.Offset

open Critical Network
open Network.Flow (Frame)
open Network.Flow.Mark (Leg Book resizeLeg)
open QFTInfra.Foundation (Point)
open Limb (lettersAt origin)
open Contact (marks Words)
open Magnetic.Word.Geometry (Ready)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {j j' : ℕ} {i : ℤ}
    {t : F.Tone} {u : Words t} {ε : ℝ}

def displacement (t : F.Tone) (z₀ : Point 2) (j : ℕ) (i : ℤ) :=
  Align.displacement t z₀ j i + (1 : Site)

def mixed (b : Book κ) (t : F.Tone) (z z₀ : Point 2) (r : Spacing)
    (n j : ℕ) (i : ℤ) (u : Words t) (e : Site) :=
  u.toList.map (tied F b z z₀ (Signal.step F j) r n e ∘
    resizeLeg (Flow.step F.period F.period_pos i) ∘ lettersAt b t)

def translated (b : Book κ) (t : F.Tone) (z z₀ : Point 2) (r : Spacing)
    (n j : ℕ) (i : ℤ) (u : Words t) (e : Site) :=
  (mixed b t z z₀ r n j i u e).map (Reconcile.Shift.move (displacement t z₀ j i))

theorem length (b : Book κ) (t : F.Tone) (z z₀ : Point 2) (r : Spacing)
    (n j : ℕ) (i : ℤ) (u : Words t) (e : Site) :
    (mixed b t z z₀ r n j i u e).length = u.card := by
  rw [mixed,List.length_map,Multiset.length_toList]

theorem word (b : Book κ) (z z₀ : Point 2) (r : Spacing) (n : ℕ)
    (hi : (j':ℤ) = j+i) (hu : Ready ε t j' u) {e : Site} (he : ‖e‖ ≤ 1) :
    List.Forall₂ Nearby (marks b t j' u) (translated b t z z₀ r n j i u e) := by
  rw [marks,Short.code,translated,mixed,List.map_map,List.forall₂_map_left_iff,
    List.forall₂_map_right_iff,List.forall₂_same]
  intro a ha
  rw [← Limb.lattice_eq b _ _ _ (hu.safe.allowed _ (Multiset.mem_toList.mp ha)),scaled F hi]
  exact letter _ _ _ _ _ _ _ _ _ he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align.Offset
end
