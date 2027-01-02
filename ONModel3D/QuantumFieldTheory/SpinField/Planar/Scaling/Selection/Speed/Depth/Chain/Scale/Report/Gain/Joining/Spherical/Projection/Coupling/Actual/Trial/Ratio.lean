module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Fit a power of the long ratio to the prescribed fine grid while
retaining any fixed lower bound on the number of cells in that power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

open Filter Network Network.Flow
open Registration (Model)
open Shield.Frontier.Letter.Activation.Route.Trace
open scoped Topology

variable {κ : Type} {F G : Frame κ} {M : Model F} {D : ℝ} {n j : ℕ}

theorem slot_ratio (F : Frame κ) (hD : 0 < D) (hn : D ≤ (n:ℝ)) :
    ∃ j : ℕ, D*(1/(n:ℝ)) ≤ (Slot.scale F j).val ∧
      (Slot.scale F j).val < D*F.ratio.val*(1/(n:ℝ)) := by
  have hn' := hD.trans_le hn
  have hB : 1 < F.ratio.val := one_lt_pow₀ F.period_gt F.long_pos
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div hD).mpr hn) hB
  have hp := pow_pos F.ratio.property j
  refine ⟨j,?_,?_⟩
  · rw [Slot.scale_val,← one_div,← mul_div_assoc,mul_one,div_le_div_iff₀ hn' hp,one_mul,mul_comm]
    exact (le_div_iff₀ hD).mp hj
  rw [Slot.scale_val,← one_div,← mul_div_assoc,mul_one,div_lt_div_iff₀ hp hn',one_mul]
  have ht := (div_lt_iff₀ hD).mp hj'
  rw [pow_succ',mul_comm _ D,← mul_assoc] at ht
  exact ht

structure ChartMesh (M : Model F) (D : ℝ) (n j : ℕ) : Prop where
  size : 0 < n
  fine : 1/(n:ℝ) ≤ 1/8
  radius : M.radius * (1/(n:ℝ)) ≤ 1
  cells : 16 ≤ D
  room : 2 + D*F.ratio.val ≤ M.radius
  lower : D*(1/(n:ℝ)) ≤ (Slot.scale F j).val
  upper : (Slot.scale F j).val < D*F.ratio.val*(1/(n:ℝ))

theorem chart_mesh (hD : 16 ≤ D) (hr : 2 + D*F.ratio.val ≤ M.radius)
    (hn : M.radius ≤ (n:ℝ)) : ∃ j, ChartMesh M D n j := by
  have hd := (by norm_num : (0:ℝ) < 16).trans_le hD
  have he := le_mul_of_one_le_right hd.le F.ratio_ge
  have hl : D ≤ (n:ℝ) := by linarith only [he,hr,hn]
  have hp := hd.trans_le hl
  obtain ⟨j,hj,hj'⟩ := slot_ratio F hd hl
  refine ⟨j,Nat.cast_pos.mp hp,?_,?_,hD,hr,hj,hj'⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hD,hl])
  rwa [← mul_div_assoc,mul_one,div_le_iff₀ hp,one_mul]

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
