module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Location.Label

/-! Use the actual grid center as origin for all measured labels.
Outside the registered list the substitution remains free, for the
original sites of the graph before any common translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb

open Network Network.Flow Network.Flow.Mark
open WordJet (Direction)
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Reconcile
open scoped Classical

variable {κ Ω : Type} [Fintype κ] {b : Book κ} {F : Frame κ} {z : Point 2}
    {d r : Spacing} {n : ℕ} {U : ℕ → Point 2 → Fin 2 → Ω → Direction}
    {V : Leg → Ω → Direction}

def shift (z : Point 2) (a : Leg) : Leg := (z+a.1,a.2)

theorem shift_back (z : Point 2) (a : Leg) : shift (-z) (shift z a) = a := by
  simp [shift]

def known (F : Frame κ) (b : Book κ) (z : Point 2) (d r : Spacing) (n : ℕ) (a : Leg) : Prop :=
  Location.known F b d r n (shift (-z) a)

def extend (F : Frame κ) (b : Book κ) (z : Point 2) (d r : Spacing) (n : ℕ)
    (U : ℕ → Point 2 → Fin 2 → Ω → Direction) (other : Leg → Ω → Direction)
    (a : Leg) : Ω → Direction :=
  if known F b z d r n a then Location.assign F b d r n U (shift (-z) a) else other a

def Matching (F : Frame κ) (b : Book κ) (z : Point 2) (d r : Spacing) (n : ℕ)
    (U : ℕ → Point 2 → Fin 2 → Ω → Direction) (V : Leg → Ω → Direction) : Prop :=
  ∀ t : Location.Index b n, V (shift z (Location.label F d r t)) = U t.index t.point t.color

theorem extend_matching (F : Frame κ) (b : Book κ) (z : Point 2) (d r : Spacing) (n : ℕ)
    (U : ℕ → Point 2 → Fin 2 → Ω → Direction) (other : Leg → Ω → Direction) :
    Matching F b z d r n U (extend F b z d r n U other) := by
  intro t
  have h : known F b z d r n (shift z (Location.label F d r t)) := ⟨t,(shift_back _ _).symm⟩
  rw [extend,ite_eq_left h,shift_back,Location.assigned]

theorem Matching.extend_eq (h : Matching F b z d r n U V) :
    extend F b z d r n U V = V := by
  funext a
  rw [extend]
  split
  · next ha =>
      obtain ⟨t,ht⟩ := ha
      have hz : shift z (Location.label F d r t) = a := by
        rw [ht]
        simpa only [neg_neg] using shift_back (-z) a
      rw [← ht,Location.assigned,← h t,hz]
  · rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb
end
