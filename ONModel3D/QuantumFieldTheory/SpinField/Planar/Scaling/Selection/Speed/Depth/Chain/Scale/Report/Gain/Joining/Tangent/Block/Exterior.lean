module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Channel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two separated magnetic cells reduce to the reflection form
of one centered cell. Near sites only use the ordinary second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

namespace Block

open Critical MeasureTheory StatisticalMechanics Filter
open Stress (ConformalLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Match.Sphere
open Meet.Restart (shift preserving)

variable {μ : FieldLaw 2} {m : ℕ} {w : Site → ℝ} {Δ ζ C W h : ℝ}

open Stress.Fixed.Construction.Mesh

theorem exterior {X : Row} (hp : Positive μ h) (hc : ConformalLaw μ h)
    (hx : X.localCell) (hs : X.square μ) (he : 0 ≤ Δ+ζ) (hh : High μ h (Δ+ζ) X) :
    Pair μ Δ ζ ((16:ℝ)^(2*(Δ+ζ))) X := by
  intro j
  let p := 2*(Δ+ζ)
  have hp' : 0 ≤ p := by unfold p; positivity
  have hd : 0 < 1+‖j‖ := by positivity
  have hu : Row.pair μ X (X.translate Δ (embed j)) =
      Row.pair μ X (X.translate h (embed j)) := by simp only [Row.pair,translated]
  rw [hu]
  rcases le_total (1+‖j‖) 16 with hj|hj
  · have ha := Row.translate_abs hc hx.1 hs 0 (embed j)
    rw [Row.translate_zero] at ha
    refine ha.trans ?_
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hd _),mul_comm (Row.pair μ X X)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd.le hj hp') (Row.pair_nonneg ..)
  let s : Spacing := ⟨16 / (1+‖j‖),div_pos (by norm_num) hd⟩
  have hr : s.val ≤ 1 := (div_le_one hd).mpr hj
  have hm : 8 ≤ s.val * ‖embed j‖ := by
    rw [show ‖embed j‖ = ‖j‖ from Grid.norm_embed j]
    change 8 ≤ 16 / (1+‖j‖) * ‖j‖
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith only [hj]
  refine (hp.cell_abs hc hx hs hr hm).trans ((hh s hr).trans_eq ?_)
  change (16 / (1+‖j‖))^p * _ = _
  rw [Real.div_rpow (by norm_num) hd.le,div_mul_eq_mul_div]

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
