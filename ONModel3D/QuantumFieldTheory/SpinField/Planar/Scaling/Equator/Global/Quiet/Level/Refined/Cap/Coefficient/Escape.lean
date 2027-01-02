module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Realize
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Approximate an arbitrary height from within the same depth interval, avoiding any countable exceptional set. The change in the two principal coefficients is continuous at this height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient

open Filter Set Metric
open Twist
open scoped Topology
variable {k N m : ℕ} {c s d l e K L σ τ u : ℝ} {a : ℝ → ℂ}
    {S : Set ℝ}

theorem continuous_change (ha : Continuous a) (d : ℝ) :
    Continuous (change a d) := by
  have h₁ := ha.comp (Real.continuous_arsinh.comp ((continuous_const (y := (2:ℝ))).mul
    (continuous_id (X := ℝ))))
  exact (h₁.const_smul ((2:ℝ)^d)).sub (ha.comp Real.continuous_arsinh)

theorem nearby (_hs : 0 < |s|) : Sheet.orientation s / |s|⁻¹ = s := by
  rw [div_inv_eq_mul,Sheet.orientation]
  split
  · rw [one_mul,abs_of_nonneg (by assumption)]
  · rw [neg_one_mul,abs_of_neg (by linarith only [‹¬0 ≤ s›]),neg_neg]

theorem escape (h : S.Countable) (ha : Continuous a) (hs : 0 < |s|)
    (hd : Fan.Height k N c |s|⁻¹) (m : ℕ) (d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < |t| ∧ |t|⁻¹ ∉ S ∧ Fan.Height k N c |t|⁻¹ ∧
      Log.loss |t|⁻¹ m ≤ 2*Log.loss |s|⁻¹ m ∧ ‖change a d t - change a d s‖ < ε := by
  have hp := inv_pos.mpr hs
  have hh : ContinuousAt (fun r => change a d (Sheet.orientation s/r)) |s|⁻¹ :=
    (continuous_change ha d).continuousAt.comp
      (continuousAt_const.div continuousAt_id hp.ne')
  have ht : Tendsto (fun r => change a d (Sheet.orientation s/r)) (𝓝 |s|⁻¹)
      (𝓝 (change a d s)) := by simpa only [nearby hs] using hh.tendsto
  have hc : ContinuousAt (fun r => Log.loss r m) |s|⁻¹ := by
    unfold Log.loss
    fun_prop (disch := exact hp.ne')
  have hv : Log.loss |s|⁻¹ m < 2*Log.loss |s|⁻¹ m :=
    by linarith only [show 0 < Log.loss |s|⁻¹ m by unfold Log.loss; positivity]
  obtain ⟨x,y,hxy,hg⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (((ht.eventually (ball_mem_nhds _ hε)).and (hc.tendsto.eventually_lt_const hv)).and
      ((eventually_gt_nhds hp).and (eventually_gt_nhds hd.low)))
  obtain ⟨r,hr,h₁,h₂⟩ := (h.dense_compl ℝ).exists_between hxy.1
  obtain ⟨⟨hh',hl⟩,hp',he⟩ := hg ⟨h₁,h₂.trans hxy.2⟩
  have ht' : |Sheet.orientation s/r| = r⁻¹ := by
    rw [abs_div,Sheet.orientation_abs,abs_of_pos hp',one_div]
  refine ⟨Sheet.orientation s/r,?_,?_,?_,?_,?_⟩
  · rw [ht']; exact inv_pos.mpr hp'
  · rwa [ht',inv_inv]
  · rw [ht',inv_inv]; exact ⟨he,h₂.le.trans hd.high⟩
  · rw [ht',inv_inv]; exact hl.le
  exact (dist_eq_norm ..).symm.trans_lt (mem_ball.mp hh')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
