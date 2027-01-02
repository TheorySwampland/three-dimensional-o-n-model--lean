module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Pole
import Mathlib.Tactic.Linarith

/-! Choose the pole beyond all the original protected balls. Every pair used to change the units will have separation greater than their combined radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection

open Network Network.Flow
open Network.Flow.Room (Proper)
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Selection.Letter.Period.Magnetic.Short (Cloud locations units)
open Selection.Letter.Period.Magnetic.Short.Free.Fields (pairAt)
open Selection.Letter.Period.Magnetic.Insertion (depth colorAt)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {d s a : Spacing} {w : Flow.Family} {x y : Point 2}

set_option maxHeartbeats 950000

open Exterior (reflected shifted_free)

def Distant (F : Frame κ) (w : Flow.Family) (x : Point 2) : Prop :=
  ∀ i : Fin w.1, F.protect*(w.2 i).first + F.protect + 1 <
    QFTInfra.Foundation.radius (locations w i - x)

theorem choose_pole (F : Frame κ) (w : Flow.Family) :
    ∃ x, Distant F w x := by
  let g := fun i : Fin w.1 => F.protect*(w.2 i).first + F.protect + 1 +
    QFTInfra.Foundation.radius (locations w i - 0)
  obtain ⟨B,hB⟩ := (Set.finite_range g).bddAbove
  let d : Spacing := ⟨max 1 (B+1),zero_lt_one.trans_le (le_max_left ..)⟩
  let x : Point 2 := Pi.single 0 d.val
  refine ⟨x,fun i => ?_⟩
  have ht := Room.triangle 0 (locations w i) (Pi.single 0 d.val)
  rw [Network.Flow.radius_flip 0 (locations w i),axis_radius d] at ht
  have hi : g i ≤ B := hB ⟨i,rfl⟩
  unfold g at hi
  have hh : B+1 ≤ d.val := le_max_right ..
  linarith only [hi,hh,ht]

theorem Distant.positive (h : Distant F w x) (hf : 0 < F.protect) (i : Fin w.1) :
    1 < QFTInfra.Foundation.radius (locations w i - x) := by
  linarith only [h i,hf,mul_pos hf (w.2 i).first_pos]

theorem Distant.excludes (h : Distant F w x) (hf : 0 < F.protect) :
    x ∉ Set.range (locations w) := by
  rintro ⟨i,hi⟩
  have hh := h.positive hf i
  rw [hi,Room.radial_zero] at hh
  exact (not_lt_of_ge zero_le_one) hh

def imageWord (w : Flow.Family) (x : Point 2) (s : Spacing) : Flow.Family :=
  ⟨w.1,fun i => .inl (reflected (locations w) x i,s,colorAt w i)⟩

theorem image_plain : Plain (imageWord w x s) := fun _ => rfl

theorem image_color : colorAt (imageWord w x s) = colorAt w := rfl

theorem image_location : locations (imageWord w x s) = reflected (locations w) x := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection
end
