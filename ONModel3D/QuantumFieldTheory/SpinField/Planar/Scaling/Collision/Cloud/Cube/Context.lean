module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Cube.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Sample.Linear

/-! Mark one occurrence of a window in an arbitrary list of samples.
Only that occurrence is replaced by a point. All remaining occurrences
retain their original positions and independent sampling weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open QFTInfra.Foundation
open Replica.Free (Dose mirrorDose)
open Collision.Ring (Wall)

theorem sample_context (w : Dose) (L M : List Dose) (f : List Site → ℝ) :
    sample (L ++ w :: M) f = sum w fun i => sample (L ++ atom i :: M) f := by
  simp_rw [sample_append,sample_atom]
  rw [show (fun p => sample (w :: M) (fun q => f (p ++ q))) =
    fun p => sum w (fun i => sample M (fun q => f (p ++ i :: q))) from rfl]
  unfold sum
  rw [sample_sum L w.support (fun i p => w i * sample M (fun q => f (p ++ i :: q)))]
  simp only [sample_const_mul]

variable (n : ℕ) (x : Point 2) (r : ℝ)

theorem sample_cube (L : List Dose) (f : List Site → ℝ) :
    sample (cube n x r :: L) f = Ring.avg n x r fun i => sample L (fun p => f (i :: p)) := by
  rw [sample,sum_cube]

theorem sample_cube_context (L M : List Dose) (f : List Site → ℝ) :
    sample (L ++ cube n x r :: M) f =
      Ring.avg n x r fun i => sample (L ++ atom i :: M) f := by
  rw [sample_context,sum_cube]

theorem sample_mirror_context (w : Wall) (L M : List Dose) (f : List Site → ℝ) :
    sample (L ++ mirrorDose w.axis (w.height n) (cube n x r) :: M) f =
      Ring.avg n x r fun i => sample (L ++ atom (w.flip n i) :: M) f := by
  rw [sample_context,sum_mirrorDose,sum_cube]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
