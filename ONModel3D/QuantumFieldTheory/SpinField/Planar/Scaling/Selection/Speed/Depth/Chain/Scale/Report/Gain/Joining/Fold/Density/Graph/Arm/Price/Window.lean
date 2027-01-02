module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Scope.Limb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Price.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Scope.Join
import Mathlib.Tactic.Linarith

/-! One window suffices for the old reading, every bare arm and
every joined diagram, even when both clock offsets are signed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match

open Network Network.Flow Real
open QFTInfra.Foundation (Point radius)
open Graph.Measure (Scope)
open scoped Classical

variable {κ : Type} {F : Frame κ} {t₀ t : F.Tone} {v : Flow.Family}
    {A B : ℝ} {z : Point 2} {a j : ℤ}

theorem widen (h : Scope t₀ t z a v A) (hB : A ≤ B) : Scope t₀ t z a v B :=
  ⟨h.label,h.size.trans hB,h.clock.trans hB,h.center.trans (exp_le_exp.mpr hB)⟩

def reach (F : Frame κ) := max 1 (2 * log F.period)

def reserve (F : Frame κ) :=
  max 1 (max (Extent.bound F (Extent.armRate F (reach F)))
    (Extent.bound F (Extent.joinRate F (reach F))))

theorem reach_one (F : Frame κ) : 1 ≤ reach F := le_max_left _ _

theorem reserve_one (F : Frame κ) : 1 ≤ reserve F := le_max_left _ _

theorem radii (F : Frame κ) (hA : 0 ≤ A) (ha : |(a:ℝ)| ≤ A) (hj : |(j:ℝ)| ≤ A) :
    exp (-(reach F*A)) ≤ F.period^a * (F.tone j).val ∧
      F.period^a * (F.tone j).val ≤ exp (reach F*A) := by
  have he : |((a:ℝ) + (j:ℝ)) * log F.period| ≤ reach F*A := by
    rw [abs_mul,abs_of_nonneg (log_nonneg F.period_gt.le)]
    have h := mul_le_mul_of_nonneg_right
      ((abs_add_le _ _).trans (add_le_add ha hj)) (log_nonneg F.period_gt.le)
    linarith only [h,mul_le_mul_of_nonneg_right
      (show 2*log F.period ≤ reach F from le_max_right _ _) hA]
  change exp _ ≤ F.period^a * F.period^j ∧ F.period^a * F.period^j ≤ _
  rw [← zpow_add₀ F.period_pos.ne',← log_le_log_iff (exp_pos _) (zpow_pos F.period_pos _),
    ← log_le_log_iff (zpow_pos F.period_pos _) (exp_pos _),log_zpow,log_exp,log_exp,Int.cast_add]
  exact abs_le.mp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match
end
