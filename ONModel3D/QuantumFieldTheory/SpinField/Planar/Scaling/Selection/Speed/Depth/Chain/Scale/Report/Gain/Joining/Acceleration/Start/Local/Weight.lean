module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Subtraction

/-! The microscopic price ratio and the vacuum term use the same translated
sphere and the same vacancy test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

open QFTInfra.Foundation (Point)
open Network.Volume (Space)
open Letter.Period.Magnetic.Placement renaming translate → moveGraph
open Letter.Period.Magnetic.Placement (translate_price)

theorem density_translate (F : Frame κ) (i : Fin F.ends.count) (T b : ℝ) (a : Wide)
    (n : ℕ) (w : Flow.Family) (y : Space) (x : Point 2) :
    density F i T b a n (moveGraph x w) (y + Volume.center x) = density F i T b a n w y := by
  rw [density,density,tone_translate,added_translate,translate_price,translate_price]

theorem restrictDensity_translate (F : Frame κ) (i : Fin F.ends.count) (T b : ℝ)
    (a : Wide) (n : ℕ) (w : Flow.Family) (y : Space) (x : Point 2) :
    restrictDensity F i T b a n (moveGraph x w,y + Volume.center x) =
      restrictDensity F i T b a n (w,y) := by
  simp only [restrictDensity,Set.indicator,vacant_translate,density_translate]

theorem subtraction_translate (F : Frame κ) (T b : ℝ) (w : Flow.Family)
    (y : Space) (x : Point 2) :
    subtraction F T b (moveGraph x w,y + Volume.center x) = subtraction F T b (w,y) := by
  simp only [subtraction,Set.indicator,vacant_translate,tone_translate]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
