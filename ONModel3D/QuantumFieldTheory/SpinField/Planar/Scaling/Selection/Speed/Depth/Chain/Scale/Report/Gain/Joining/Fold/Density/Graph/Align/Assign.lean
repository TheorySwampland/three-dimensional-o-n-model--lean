module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Classify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Trace

/-! Separate the actual panel positions from the extra exterior
positions. Both sets index occurrences, so every factor of the
original product has its own position even after rounding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

open Critical Network
open Network.Flow (Frame)
open Network.Flow.Mark (Leg Book)
open QFTInfra.Foundation (Point)
open WordJet (Direction)
open Limb (tied lettersAt origin joint place)
open scoped Classical

variable {κ Ω : Type} [Fintype κ] {F : Frame κ} {j n : ℕ}
    {t : F.Tone} {z : Point 2} {r : Spacing} {b : Book κ} {w : Multiset Leg}

def registered (F : Frame κ) (b : Book κ) (z : Point 2) (r : Spacing) (n j : ℕ)
    (w : Multiset Leg) (k : Fin w.toList.length) : Prop :=
  Reconcile.Location.known F b (Signal.step F j) r n (Limb.shift (-z) (w.toList.get k))

abbrev Front (F : Frame κ) (b : Book κ) (z : Point 2) (r : Spacing) (n j : ℕ)
    (w : Multiset Leg) := {k : Fin w.toList.length // registered F b z r n j w k}

abbrev Rest (F : Frame κ) (b : Book κ) (z : Point 2) (r : Spacing) (n j : ℕ)
    (w : Multiset Leg) := {k : Fin w.toList.length // ¬ registered F b z r n j w k}

local notation "d" => Signal.step F j
local notation "T" => tied F b z (origin t) d r n

def label (k : Front F b z r n j w) : Reconcile.Location.Index b n :=
  (show Reconcile.Location.known F b d r n (Limb.shift (-z) (w.toList.get k.val)) from k.property).choose

theorem label_eq (k : Front F b z r n j w) :
    Limb.shift z (Reconcile.Location.label F d r (label k)) = w.toList.get k.val := by
  have h : Reconcile.Location.known F b d r n (Limb.shift (-z) (w.toList.get k.val)) := k.property
  rw [show Reconcile.Location.label F d r (label k) = _ from h.choose_spec]
  simpa only [neg_neg] using Limb.shift_back (-z) (w.toList.get k.val)

variable (U : ℕ → Point 2 → Fin 2 → Ω → Direction) (M : Signal.Mark → Ω → Direction)

theorem front_read (k : Front F b z r n j w) :
    joint b t z r n j U M (w.toList.get k.val) =
      U (label k).index (label k).point (label k).color := by
  rw [← label_eq k]
  exact Limb.extend_matching F b z d r n U (M ∘ Limb.lattice d (origin t)) (label k)

theorem rest_read (k : Rest F b z r n j w) :
    joint b t z r n j U M (w.toList.get k.val) = M (T (w.toList.get k.val)) := by
  have h : ¬ Limb.known F b z d r n (w.toList.get k.val) := k.property
  rw [joint,Limb.extend,ite_eq_right h,tied,ite_eq_right h]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
end
