module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Pair.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Scope.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Price.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Word

/-! Both the pair and its physical displacement fit one signed
window. The first endpoint serves as an anchor, independently of
the clock of the second, inserted element. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Axis

open Network Network.Flow Real
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {u v : ℤ} {A : ℝ}
    {i : Fin 2} {t₀ : F.Tone} {y : Point 2}

def budget (F : Frame κ) (N : Tuning κ) := max 2 (Extent.bound F (cost F N))

theorem two (F : Frame κ) (N : Tuning κ) : 2 ≤ budget F N := le_max_left _ _

theorem scope (hA : 1 ≤ A) (hu : |(u:ℝ)| ≤ A) (hv : |(v:ℝ)| ≤ A)
    (hy : radius (y - origin t₀) ≤ exp A)
    (hp : Room.Proper F (diagram F N u v i)) :
    ∃ t, Measure.Scope t₀ t y u (diagram F N u v i) (budget F N * A) := by
  obtain ⟨t,ht⟩ := Reconcile.Projection.exists_tone
    (show (diagram F N u v i).1 ≠ 0 from Nat.succ_ne_zero 1) hp.legal hp.tuned
  have h₀ := zero_le_one.trans hA
  have h₁ : 1 ≤ cost F N := le_max_left _ _
  have h₂ : length F N ≤ cost F N := (le_max_left _ _).trans (le_max_right _ _)
  have hr := (heights F N hA hu hv).2.trans (mul_le_mul_of_nonneg_right h₂ h₀)
  have hz := mul_pos (zpow_pos F.period_pos u) (unit F N u v).property
  have h : radius (y + F.period^u • (0 : Point 2) - origin t₀) ≤ exp (cost F N * A) := by
    rw [smul_zero,add_zero]
    exact hy.trans (exp_le_exp.mpr (le_mul_of_one_le_left h₀ h₁))
  refine ⟨t,Match.widen (Extent.witness (zero_le_one.trans h₁) hA ht
    (expense_window F N i hA hu hv) (0 : Fin 2) ((le_log_iff_exp_le hz).mp (abs_le.mp hr).1)
    ((log_le_iff_le_exp hz).mp (abs_le.mp hr).2) h) ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Axis
end
