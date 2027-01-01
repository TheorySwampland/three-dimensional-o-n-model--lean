module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Field

/-! The letter width at the start of the survey and the physical
mesh at its last layer give exactly the selected graph radix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target

open Critical Network Network.Diagram Cut
open Magnetic.Word.Geometry (site unit loc scene Accurate Fine Allowed Ready)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Stress (position)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {s : Shape} {B L j : ℕ} {R τ : Spacing} {T A δ : ℝ} {X : Data s}
    {κ : Type} {F : Flow.Frame κ} {u : Atom s}

open Real
open Stress.Fixed.Construction.Mesh.Root.Block (width_pos)

theorem clock (m L n : ℕ) :
    exp (time (log (width L)) (log (width m)) n) = width (Chain.radius m L n) := by
  induction n with
  | zero =>
    rw [time,Nat.cast_zero,mul_zero,add_zero,exp_log (Nat.cast_pos.mpr (width_pos _))]
    rfl
  | succ n ih =>
    rw [time_succ,exp_add,ih,exp_log (Nat.cast_pos.mpr (width_pos _)),
      Chain.radius,Recovery.Layer.Band.Tree.width_combine,Nat.cast_mul]

theorem visit_mesh {m : ℕ} (hm : F.period = (width m:ℝ)) (L n j : ℕ) :
    (spacing (time (log (width L)) (log (width m)) (n+j))).val * width (Chain.radius m L n) =
      (Signal.step F j).val := by
  let s := log (width L)
  let b := log (width m)
  change exp (-(time s b (n+j))) * _ = (F.period^j)⁻¹
  rw [show time s b (n+j) = time s b n + j*b by simp [time]; ring,
    exp_neg,exp_add,exp_natCast_mul,← clock m L n]
  have he : exp b = F.period := (exp_log (Nat.cast_pos.mpr (width_pos m))).trans hm.symm
  rw [he,mul_inv,mul_right_comm,inv_mul_cancel₀ (exp_pos _).ne',one_mul]

theorem unit_room (F : Flow.Frame κ) {j : ℕ} (hj : 1 ≤ j) :
    exp (-(2*log F.period)*(j:ℝ)) * F.period ≤ (Signal.step F j).val := by
  have hl := log_pos F.period_gt
  change _ ≤ (F.period^j)⁻¹
  rw [← Real.exp_log F.period_pos,← exp_add,← exp_natCast_mul,← exp_neg]
  simp only [log_exp]
  rw [exp_le_exp]
  nlinarith [show (1:ℝ) ≤ j by exact_mod_cast hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target
end
