module

public import ONModel3D.StatisticalMechanics.Cylinder.Concentration.Layer
public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Prism
import ONModel3D.StatisticalMechanics.Cylinder.Shape.Drive
import ONModel3D.StatisticalMechanics.Cylinder.Typical.Definition
import Mathlib.Tactic

/-! The field tilt has sublinear logarithmic cost in the width, whereas
the distance of any layer mean from the bulk mean has an exponential
tail in the width. Both selected layers therefore approach the same pole. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Orientation

open Filter MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Activation (total continuous_total)
open Direction (north layerMean continuous_mean)
open Shape (widths)
open Excess (lower)
open scoped Topology

variable {N L : ℕ+} {β ρ m δ ε : ℝ} {M : ℕ} [NeZero M]

private theorem tilted_bound (N L : ℕ+) (hβ : 0 < β) (hL : Even L.val) (hε : 0 < ε)
    {h : ℝ} (hh : 0 ≤ h) (j : ℕ) :
    (Bias.tilt N L β M h).real {σ |
      ε ≤ ‖layerMean (Periodic.slice j σ) - torusMean σ‖} ≤
    2 * N.val * Real.exp (-(β * ε^2 / (6 * M * N.val^2)) * L.val +
      2 * (h * Fintype.card (Periodic.T (M * L.val) L))) := by
  let T := Periodic.T (M * L.val) L
  have hb (σ : PeriodicConfig N T) :
      |h * total 0 σ| ≤ h * (Fintype.card T : ℝ) := by
    have hu : |torusMean σ 0| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le ..).trans (Typical.mean_bound σ)
    rw [Shape.total_eq,← mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg hh (Nat.cast_nonneg _))]
    exact mul_le_of_le_one_right (by positivity) hu
  have hc := ((continuous_mean.comp (Periodic.continuous_slice N L (j : ZMod (M*L.val)))).sub
    (continuous_torusMean N T)).norm
  refine (Selected.perturb (μ := Periodic.law N L β (M*L.val))
    ((continuous_total (0 : Fin N) T).const_mul h).measurable hb
    (measurableSet_le measurable_const hc.measurable)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (Concentration.whole L N hβ (hL.mul_left M) hL j hε.le) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,Nat.cast_mul]
  have := Shape.width_pos L
  congr 3
  field_simp

theorem difference (N : ℕ+) (hβ : 0 < β) (hρ : 0 < ρ) (hm : 0 < m)
    (M : ℕ) [NeZero M] (hδ : 0 < δ) (j : ℕ+ → ℕ) (hε : 0 < ε) :
    Tendsto (fun L => (Bias.tilt N L β M (Shape.field L ρ m (lower δ L))).real
      {σ | ε ≤ ‖layerMean (Periodic.slice (j L) σ) - torusMean σ‖}) widths (𝓝 0) := by
  let c := β * ε^2 / (6 * M * N.val^2)
  have hc : 0 < c := by
    have := Shape.width_pos N
    have : 0 < (M:ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
    unfold c
    positivity
  have hd := (Excess.lower_small hδ).const_mul (2 * Shape.drive ρ m M)
  rw [mul_zero] at hd
  have ht := (Real.tendsto_exp_atBot.comp
    (Skew.width_limit.const_mul_atTop_of_neg (neg_neg_of_pos (half_pos hc)))).const_mul
      (2 * N.val : ℝ)
  rw [mul_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [Shape.even,hd.eventually_le_const (half_pos hc)] with L hL he
  refine (tilted_bound (M := M) N L hβ hL hε
    (Shape.field_pos L hρ hm (Excess.lower_pos δ L)).le (j L)).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [Shape.field_eq,mul_right_comm _ (lower δ L),Shape.scale_card]
  change -c * L.val + 2 * (Shape.drive ρ m M * L.val * lower δ L) ≤ -(c/2)*L.val
  linarith only [mul_le_mul_of_nonneg_right he (Shape.width_pos L).le]

theorem selected (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (hρ : 0 < ρ) (M : ℕ) [NeZero M] (hδ : 0 < δ) (hd : δ < 1)
    (j : ℕ+ → ℕ) (hε : 0 < ε) :
    Tendsto (fun L => (Bias.tilt N L β M
      (Shape.field L ρ (spontaneousMagnetization N β) (lower δ L))).real
      {σ | ε ≤ ‖layerMean (Periodic.slice (j L) σ) -
        spontaneousMagnetization N β • (north N).val‖}) widths (𝓝 0) := by
  have ht := (difference N hβ hρ hm M hδ j (half_pos hε)).add
    (Selected.converges hN hβ hm hρ M hδ hd (half_pos hε))
  rw [add_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) (.of_forall fun L =>
    (measureReal_mono ?_).trans (measureReal_union_le _ _)) ht
  intro σ hσ
  by_contra he
  have he' := not_or.mp he
  exact (not_lt_of_ge hσ) ((norm_sub_le_norm_sub_add_norm_sub _ (torusMean σ) _).trans_lt
    ((add_lt_add (lt_of_not_ge he'.1) (lt_of_not_ge he'.2)).trans_eq (add_halves ε)))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Orientation
