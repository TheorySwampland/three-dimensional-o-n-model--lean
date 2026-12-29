module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Shoulder.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Prefix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Both shoulder costs spend the cap part of a single reading.
The term involving the unit arm uses only the fixed critical bound.
Return to raw time after establishing the cost at smoothed time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Filter MeasureTheory Set Real StatisticalMechanics
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open NonGaussian (betaChi)
open Plane (entropy)
open Window (aperture)
open Solo (signal cap q near far error)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {α p z γ x θ ε : ℝ} {t : ℕ → ℝ}

open Window.Pulse

private theorem bill {P E R L N A W B : ℝ} (hp : 0 < p) (hB : 0 ≤ B)
    (he : 0 ≤ E) (he' : E ≤ R) (ha : A ≤ B) (hl : L + N ≤ 4097*P)
    (ht : p*P ≤ W) :
    E*(1+A)+L+N ≤ (1+B)*R + (4097/p)*W := by
  have hc : 4097*P ≤ (4097/p)*W := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith only [ht]
  rw [mul_comm (1+B)]
  exact (add_assoc _ _ _).le.trans (add_le_add
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl ha) he).trans
      (mul_le_mul_of_nonneg_right he' (by positivity))) (hl.trans hc))

theorem Calm.shoulder_smooth (h : Calm (entropy ν) α p z γ t)
    (hν : IsFreeBoundaryState betaChi ν) :
    Cost t γ (fun j => smooth α (error (entropy ν) (exp (aperture z j)))) := by
  obtain ⟨δ,C,hδ,hC,hb⟩ := Solo.Side.bound hν h.alpha h.slow
  obtain ⟨B,hB,harm⟩ := Prefix.arm_bound hν
  have hp := h.power.1
  have hw := ((Cost.rate t γ (show 0 ≤ 1+B by positivity)).add
    ((h.toll hν).scale (by positivity : 0 ≤ 4097/p))).scale hC
  have he := (aperture_tendsto z).eventually_le_const hδ
  refine hw.mono ?_ ?_
  · filter_upwards [he] with j hj
    have hm : Measurable (error (entropy ν) (exp (aperture z j))) :=
      Solo.measurable_soloError (Plane.strip hν) measurable_exp measurable_const
    exact (continuous_smooth h.alpha hm (hb _ ⟨exp_pos _,hj⟩ 0).1).intervalIntegrable
  filter_upwards [he] with j hj s
  refine (hb _ ⟨exp_pos _,hj⟩ s).2.trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact bill hp hB (rpow_nonneg (exp_pos _).le _) (h.eighth j) (harm α h.alpha s)
    (ShoulderFee.both hν h.alpha h.power (h.aperture_small j) s)
    (ShoulderFee.cap_paid hν h.alpha hp (h.aperture_small j) j s)

private theorem local_error (ha : 0 < α) {Y : ℝ → ℝ} (h : Weighted α Y 0) (a b : ℝ) :
    IntervalIntegrable Y volume a b := by
  have hn (v : ℝ) : timeKernel α v ≠ 0 := by unfold timeKernel; positivity
  have hc : Continuous (fun v => (timeKernel α v)⁻¹) :=
    (show Continuous (timeKernel α) from by unfold timeKernel; fun_prop).inv₀ hn
  have hi : Integrable (fun v => timeKernel α v * Y v) := by
    simpa only [Weighted,zero_add] using h
  have hj := (hi.intervalIntegrable (a := a) (b := b)).continuousOn_mul hc.continuousOn
  simpa only [inv_mul_cancel_left₀ (hn _)] using hj

theorem Calm.shoulder (h : Calm (entropy ν) α p z γ t)
    (hν : IsFreeBoundaryState betaChi ν) :
    Cost t γ (fun j => error (entropy ν) (exp (aperture z j))) := by
  obtain ⟨δ,C,hδ,_,hb⟩ := Solo.Side.bound hν h.alpha h.slow
  have hw : ∀ᶠ j in atTop, ∀ u,
      Weighted α (error (entropy ν) (exp (aperture z j))) u := by
    filter_upwards [(aperture_tendsto z).eventually_le_const hδ] with j hj u
    exact (hb _ ⟨exp_pos _,hj⟩ u).1
  refine (h.shoulder_smooth hν).raw h.alpha ?_ ?_ hw (.of_forall fun _ _ => le_rfl)
  · filter_upwards [hw] with j hj
    exact local_error h.alpha (hj 0)
  exact .of_forall fun j u => Sweep.Shoulder.soloError_nonneg (Plane.strip hν)
    (Plane.reflection hν) (Probe.Straight.Side.exterior hν) (exp_pos u) (exp_pos _)
    ((h.aperture_small j).trans_lt (by linarith only [pi_gt_three]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
end
