module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Budget.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Work
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Driver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Both weights for the isolated shoulder are bounded by the same
power law. This bounds the reserve uniformly over thermal rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

open StatisticalMechanics
open Solo (signal q)
variable {α p x : ℝ}

open Solo (far near)

theorem signal_compare (hIn : Surface.Drift.Input) (τ : Length.Band) (ha : 0 < α)
    {g : ℝ → ℝ} {B C : ℝ} (hg : Measurable g)
    (hb : ∀ θ ∈ Ioo (0:ℝ) (π/2), |g θ| ≤ B)
    (hu : ∀ θ ∈ Ioo (0:ℝ) (π/2), g θ ≤ C*q p 1 θ) (t : ℝ) :
    smooth α (signal (Surface.entropy τ) g) t ≤ C*smooth α (retained (Surface.entropy τ) p) t := by
  have hs := Surface.strip τ
  have hw := Solo.Signal.weighted hs (Surface.entropy_reflection τ) ha (Surface.Drift.Prefix.straight hIn τ ha t) hg hb
  rw [← Solo.smooth_scale]
  refine Solo.smooth_mono ha hw ((retained_weighted hIn τ ha p t).scale _) ?_
  intro u
  have hq := Solo.Profile.integrable hs (Solo.q_measurable measurable_const
    measurable_const measurable_id) (fun _ h => Solo.q_bound p one_pos h) u
  rw [retained,signal,signal,← integral_const_mul]
  refine setIntegral_mono_on (Solo.Profile.integrable hs hg hb u)
    (hq.const_mul _) measurableSet_Ioo ?_
  intro θ hθ
  have hv := UniqueCFT.Selection.WingMotion.charge_nonneg hs (exp_pos u)
    (show θ ∈ Ioo (0:ℝ) π from ⟨hθ.1,hθ.2.trans_le (half_le_self pi_pos.le)⟩)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu θ hθ) (mul_nonneg zero_le_two hv)


open Window.Pulse

theorem reserve_bound (hIn : Surface.Drift.Input) (ha : 0 < α) (hu : α < 1/64)
    (hp : p ∈ Ioc (0:ℝ) (1/12)) :
    ∀ᶠ x in atBot, ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : Length.Band, ∀ t,
      Weighted α (reserve (Surface.entropy τ) x) t ∧
      smooth α (reserve (Surface.entropy τ) x) t ≤ K*(1+smooth α (Equator.Loop.Time.Fixed.action (Surface.entropy τ) p x) t) := by
  obtain ⟨δ,C,hδ,hC,h⟩ := Surface.Drift.Solo.Side.bound hIn ha hu
  obtain ⟨B,hB,hb⟩ := Surface.Drift.Solo.strip_bound hIn ha
  obtain ⟨W,hW,hw⟩ := hIn.unit
  filter_upwards [tendsto_exp_atBot.eventually (gt_mem_nhds (lt_min hδ
    (by norm_num : (0:ℝ) < 1/16)))] with x hx
  have h₀ := lt_min_iff.mp hx
  have hx' : exp x ∈ Ioc (0:ℝ) 1 := ⟨exp_pos _,by linarith only [h₀.2]⟩
  let A := B+C*(1+W)
  let D := C*(4096/exp x+1)
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨A+D,add_nonneg hA hD,fun τ t => ?_⟩
  obtain ⟨he,hm⟩ := h τ _ ⟨exp_pos x,h₀.1.le⟩ t
  have hX := Surface.Drift.Solo.strip_weighted hIn τ ha t
  have hr : 0 ≤ smooth α (retained (Surface.entropy τ) p) t :=
    smooth_nonneg ha (retained_nonneg hIn τ p) t

  have hF := signal_compare (p := p) hIn τ ha (g := Solo.far (exp x))
    (Solo.far_measurable measurable_const measurable_id)
    (fun _ => Solo.far_bound hx') (fun _ => far_weight hp hx') t
  have hN := signal_compare (p := p) hIn τ ha (g := Solo.near (exp x)) (C := 1)
    (Solo.near_measurable measurable_const measurable_id)
    (fun _ => Solo.near_bound hx') (fun _ hθ => by rw [one_mul]; exact near_weight hp hx' hθ) t
  have hE := mul_le_of_le_one_left (add_nonneg zero_le_one (Surface.Drift.Solo.arm_nonneg hIn τ ha t))
    (rpow_le_one hx'.1.le hx'.2 (by norm_num : (0:ℝ) ≤ 1/8))
  have hU := hE.trans (add_le_add le_rfl (Surface.Drift.Prefix.smooth_bound_of hIn τ ha (hw τ) t))
  have hV := hm.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hU hF) hN) hC)
  have hc : smooth α (retained (Surface.entropy τ) p) t ≤ smooth α (Equator.Loop.Time.Fixed.action (Surface.entropy τ) p x) t := by
    rw [action_eq hIn τ ha hp.1 h₀.2.le]
    exact (le_add_of_nonneg_right (smooth_nonneg ha
      (Surface.Drift.Solo.work_positive hIn τ hp.1 h₀.2.le) t)).trans
      (le_add_of_nonneg_right (smooth_nonneg ha (Surface.Drift.profile_order hIn τ hp.1 h₀.2.le) t))
  refine ⟨hX.add he,?_⟩
  change smooth α (fun u => pairLog (Surface.entropy τ) u + Solo.error (Surface.entropy τ) (exp x) u) t ≤ _
  rw [Solo.smooth_sum hX he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hc) (add_nonneg hA hD))
  have hh := mul_nonneg hA hr
  unfold A D
  unfold A at hh
  unfold D at hD
  linarith only [hb τ t,hV,hh,hD]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed
end
