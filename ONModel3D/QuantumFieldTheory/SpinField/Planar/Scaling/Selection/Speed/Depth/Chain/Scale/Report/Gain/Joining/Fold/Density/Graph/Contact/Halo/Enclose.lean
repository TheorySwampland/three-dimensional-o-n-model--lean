module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.RegionSum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Cap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The outer end of a stack stays within the first core sphere, independently of depth. This keeps the logarithmic height cost to one long step per shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Rooted Hulled)
open Time (Fits Enclosed Margin height rootHeight extent)
open QFTInfra.Foundation (Point radius)
open Real (exp log)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {z : Rooted}
    {j : ℕ} {y : Point 2} {δ : ℝ}

theorem stack (F : Frame κ) {R : ℝ} {q : Sphere} (hq : Fits R q) (j : ℕ) :
    Enclosed F (R+j*log F.ratio.val) q.1 (Flow.ring (F.sink j q) j) := by
  cases j with
  | zero => exact fun i => Fin.elim0 i
  | succ j =>
    intro i
    have h := hq.sink F (j+1)
    refine ⟨(Flow.Room.radial_zero q.1).le.trans (Real.exp_pos _).le,h.bounds.1,?_⟩
    have ht : (F.sink (j+1) q).2.val * F.ratio.val^(j+1) = q.2.val := by
      change (F.ratio.val ^ (-((j+1:ℕ):ℤ)) * q.2.val) * _ = _
      rw [zpow_neg,zpow_natCast,mul_right_comm,inv_mul_cancel₀
        (pow_pos F.ratio.property _).ne',one_mul]
    exact ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ F.ratio_ge (Nat.le_succ j)) (F.sink (j+1) q).2.property.le).trans_eq
        ht).trans (hq.bounds.2.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right
          (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg F.ratio_ge)))))

theorem inside (F : Frame κ) (N : Tuning κ) (z : Rooted) (j : ℕ) :
    Enclosed F (Time.inward F N + rootHeight F z + j*log F.ratio.val)
      z.2.1.1 (F.husk N (z,j)) := by
  have h₁ := abs_nonneg (log (F.finer N.core).val)
  have h₂ := abs_nonneg (log (F.finer N.soft).val)
  have h₃ := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (Real.log_nonneg F.ratio_ge)
  have hq : Fits (rootHeight F z) z.2.1 := Time.fits_pad F z.1 z.2.1
  have hw : Enclosed F (rootHeight F z) z.2.1.1 z.1 := Time.enclosed_pad F z.1 z.2.1
  have hr := stack F (hq.resize (F.finer N.core)) j
  have hs := (hq.sink F j).resize (F.finer N.soft)
  have ht : Enclosed F (|log (F.finer N.soft).val| + (rootHeight F z+j*log F.ratio.val))
      z.2.1.1 (Flow.leaf (Flow.resize (F.finer N.soft) (F.sink j z.2.1),z.2.2)) :=
    fun _ => ⟨(Flow.Room.radial_zero z.2.1.1).le.trans (Real.exp_pos _).le,hs.bounds⟩
  unfold Time.inward
  refine (hw.mono ?_).join ((hr.mono ?_).join (ht.mono ?_)) <;> linarith only [h₁,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo
end
