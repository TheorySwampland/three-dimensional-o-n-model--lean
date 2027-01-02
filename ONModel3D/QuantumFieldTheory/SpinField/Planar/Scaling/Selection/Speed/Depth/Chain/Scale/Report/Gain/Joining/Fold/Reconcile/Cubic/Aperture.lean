module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Aperture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At the outer end of an arm every leg has the same reference height. Both calibration apertures eventually fit this height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Critical Filter Reference Network Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (width_extent)
open Relay.Layout (height point mark)
open Relay.Positive (inner)
open QFTInfra.Foundation (Point radius)
open scoped Classical Topology

variable {κ : Type} {F : Flow.Frame κ} {m j n₀ : ℕ} {R ρ τ : Spacing}

theorem zero_scale (hw : F.period = (width m:ℝ)) (j : ℕ) :
    (Lag.Axis.scale F 0 j).val = (width m:ℝ)^j := by
  change (F.period ^ 0 / F.period ^ j)⁻¹ = _
  rw [pow_zero,one_div,inv_inv,hw]

theorem height_bound (hw : F.period = (width m:ℝ)) (hτ : τ.val ≤ 1) (j : ℕ) :
    height τ (Lag.Axis.scale F 0 j) ≤ width m * width m^j := by
  apply Nat.floor_le_of_le
  rw [zero_scale hw,Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (hτ.trans (Nat.one_le_cast.mpr (width_pos _))) (by positivity)

private theorem fixed_unit {b : ℝ} (hb : 1 < b) (τ : Spacing) :
    ∀ᶠ j : ℕ in atTop, b ^ (-(j:ℝ)/3) ≤ τ.val := by
  have hp := zero_lt_one.trans hb
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (-3 * Real.log τ.val / Real.log b)] with j hj
  rw [div_le_iff₀ (Real.log_pos hb)] at hj
  rw [Real.rpow_def_of_pos hp,← Real.exp_log τ.property,Real.exp_le_exp]
  linarith only [hj]

theorem single_fit (hw : F.period = (width m:ℝ)) (hτ : τ.val ≤ 1) (hρ : ρ.val ≤ 1) :
    ∀ᶠ j : ℕ in atTop,
      TreeJet.Layout.Fits m 1 j (Relay.Layout.diameter ρ τ (Lag.Axis.scale F 0 j)) := by
  have hbase := F.period_gt.trans_eq hw
  obtain ⟨g,hg⟩ := exists_nat_ge (32 / ρ.val)
  rw [div_le_iff₀ ρ.property,mul_comm] at hg
  filter_upwards [TreeJet.Layout.third_room 1 hbase (Contact.sizeBox m) g,fixed_unit hbase τ]
    with j hj ht
  let a : Signal.Mark := (0,height τ (Lag.Axis.scale F 0 j),0)
  have he := TreeJet.Layout.shrink (a := a) (m := m) (j := j) (N := 1) hg
    (by change _ ≤ height τ (Lag.Axis.scale F 0 j)
        rw [height,zero_scale hw,mul_comm τ.val]
        exact hj _ ht)
  obtain ⟨h₁,h₂⟩ := TreeJet.Layout.third_fit hbase
    (show 0 < Contact.sizeBox m by unfold Contact.sizeBox; positivity) (by decide : 0 < 32) he
  refine ⟨⟨by exact_mod_cast hbase,h₁⟩,?_,?_⟩
  · rw [TreeJet.Layout.cell,width_extent]
    exact h₂
  exact (Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)).trans
    (height_bound hw hτ j)

theorem outer_zone (hw : F.period = (width m:ℝ)) (hτ : τ.val ≤ 1)
    (hR : R.val ≤ 1/4096) (hρ : 64*ρ.val ≤ R.val) :
    ∀ᶠ j : ℕ in atTop, Relay.Layout.Zone m 1 j 0 R ρ τ (Lag.Axis.scale F 0 j) := by
  have hb := F.period_gt.trans_eq hw
  have hp := zero_lt_one.trans hb
  have he := tendsto_pow_const_mul_const_pow_of_lt_one (4*1+8)
    (inv_nonneg.mpr hp.le) (inv_lt_one_of_one_lt₀ hb)
  filter_upwards [Relay.Layout.available (Nat.one_lt_cast.mp hb) (N := 1) le_rfl hR hρ hτ 1,
    he.eventually (gt_mem_nhds zero_lt_one)] with j hj h
  refine hj 0 (by simp) _ ?_ ?_
  · rw [inv_pow,← div_eq_mul_inv,div_lt_iff₀ (pow_pos hp j),one_mul] at h
    rw [zero_scale hw]
    exact h.le
  rw [zero_scale hw,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
