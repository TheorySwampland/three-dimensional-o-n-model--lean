module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection.Ratio

/-! Rebase all reflected legs at the new period unit. Each multiplier accounts for the old unit and the exact inversion weight of the corresponding point. -/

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

open Selection.Letter.Period.Magnetic.Print (Character)
open Spherical.Atlas (factorAt)

variable {J : Type} [CommRing J] {χ : ℝ → J}

def factor (χ : ℝ → J) (w : Flow.Family) (x : Point 2) (s : Spacing) :=
  ∏ i : Fin w.1, multiplier χ (QFTInfra.Foundation.radius (locations w i - x))
    (w.2 i).first s.val

theorem rebase (h : Character χ) (w : Flow.Family) (x : Point 2) (s : Spacing) :
    factor χ w x s * units χ (imageWord w x s) =
      units χ w * ∏ i, χ (factorAt (locations w i - x)) := by
  unfold factor units
  change (∏ i, multiplier χ (QFTInfra.Foundation.radius (locations w i - x))
    (w.2 i).first s.val) * (∏ _ : Fin w.1, χ s.val) = _
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => restore h s.property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection
end
