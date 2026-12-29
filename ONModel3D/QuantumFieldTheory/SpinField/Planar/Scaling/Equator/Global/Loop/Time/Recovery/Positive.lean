module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Shoulder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recover the nonnegative discrepancy from its signed primitive.
The constant pair charge can be bounded separately at each time
because its coefficient is the sampled aperture itself. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Filter MeasureTheory Set Real StatisticalMechanics
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open NonGaussian (betaChi)
open Plane (entropy)
open Window (aperture lossRate table)

variable {S : Finset Sweep.Site → ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {α p z C D γ q : ℝ} {T t : ℕ → ℝ} {k : ℕ → ℕ}

variable {x a b u H K : ℝ} {j : ℕ}

open Solo (signal cap)


open Probe.Straight
open UniqueCFT.Selection.WingMotion (freeSlope)

theorem integral_of_weighted {Y : ℝ → ℝ} (ha : 0 < α) (h : Weighted α Y 0) (a b : ℝ) :
    IntervalIntegrable Y volume a b := by
  have hn (s : ℝ) : timeKernel α s ≠ 0 := by unfold timeKernel; positivity
  have hc : Continuous (fun s => (timeKernel α s)⁻¹) :=
    (show Continuous (timeKernel α) from by unfold timeKernel; fun_prop).inv₀ hn
  have hi : Integrable (fun s => timeKernel α s * Y s) := by
    simpa only [Weighted,zero_add] using h
  have hj := (hi.intervalIntegrable (a := a) (b := b)).continuousOn_mul hc.continuousOn
  simpa only [inv_mul_cancel_left₀ (hn _)] using hj

private theorem weighted_debit (hν : IsFreeBoundaryState betaChi ν)
    (ha : 0 < α) (ha' : α < 1/64) (z : ℝ) :
    ∀ᶠ j in atTop, ∀ s, Weighted α (debit (entropy ν) (aperture z j) j) s ∧
      smooth α (debit (entropy ν) (aperture z j) j) s =
        exp (aperture z j) * smooth α (pairLog (entropy ν)) s +
        4*smooth α (Solo.error (entropy ν) (exp (aperture z j))) s +
        smooth α (loss (entropy ν) (exp (aperture z j)/2) (Drift.span j)) s := by
  obtain ⟨δ,_,hδ,_,hh⟩ := Solo.Side.bound hν ha ha'
  filter_upwards [(aperture_tendsto z).eventually_le_const hδ] with j hj s
  have hf := (Solo.strip_weighted hν ha s).scale (exp (aperture z j))
  have he := (hh _ ⟨exp_pos _,hj⟩ s).1.scale 4
  have hl := (Retained.Compare.hard (Plane.strip hν) ha (Drift.span_mem j).1
    (half_pos (exp_pos (aperture z j))) (Prefix.straight hν ha s)).1
  refine ⟨(hf.add he).add hl,?_⟩
  unfold debit
  rw [Solo.smooth_sum (hf.add he) hl,Solo.smooth_sum hf he,Solo.smooth_scale,Solo.smooth_scale]

private theorem Calm.weighted (h : Calm (entropy ν) α p z γ t)
    (hν : IsFreeBoundaryState betaChi ν) :
    ∀ᶠ j in atTop, ∀ s, Weighted α (remainder (entropy ν) p z j) s ∧
      smooth α (remainder (entropy ν) p z j) s =
        π⁻¹ * smooth α (driver (entropy ν) p (aperture z j)) s -
          (smooth α (arm (entropy ν) (Drift.span j)) s - smooth α (pairLog (entropy ν)) s) +
        2 * (exp (aperture z j) * smooth α (pairLog (entropy ν)) s +
          4*smooth α (Solo.error (entropy ν) (exp (aperture z j))) s +
          smooth α (loss (entropy ν) (exp (aperture z j)/2) (Drift.span j)) s) := by
  filter_upwards [weighted_debit hν h.alpha h.slow z] with j hj s
  have hd := ((driver_weighted hν h.alpha h.power.1 (h.aperture_small j)).all h.alpha
    (driver_measurable hν h.power.1 _) s).scale π⁻¹
  have hg := gap_weighted hν h.alpha j s
  have he := (hj s).1.scale 2
  refine ⟨(Solo.weighted_diff hd hg).add he,?_⟩
  unfold remainder
  rw [Solo.smooth_sum (Solo.weighted_diff hd hg) he, Solo.smooth_diff hd hg,
    Solo.smooth_scale, Solo.smooth_scale,gap_smooth hν h.alpha,(hj s).2]

theorem Calm.positive (h : Calm (entropy ν) α p z γ t)
    (hν : IsFreeBoundaryState betaChi ν) : Cost t γ (remainder (entropy ν) p z) := by
  obtain ⟨D,hD,hd⟩ := Solo.strip_bound hν h.alpha
  have hE := (((Cost.rate t γ hD).add
    ((h.shoulder_smooth hν).scale (by norm_num : (0:ℝ) ≤ 4))).add (h.angular hν)).scale zero_le_two
  have hF := (((h.flux hν).scale (inv_pos.mpr pi_pos).le).add (h.difference hν)).add hE
  have hw := h.weighted hν
  refine hF.raw h.alpha ?_ (.of_forall fun j s => (envelope hν h.power.1
    (h.aperture_small j) s).1) (hw.mono fun j hj s => (hj s).1) ?_
  · exact hw.mono fun j hj => integral_of_weighted h.alpha (hj 0).1
  filter_upwards [hw] with j hj s
  have hx := rpow_le_rpow_of_exponent_ge (exp_pos (aperture z j))
    (by linarith only [h.aperture_small j]) (by norm_num : (1/8:ℝ) ≤ 1)
  rw [rpow_one] at hx
  rw [(hj s).2,sub_eq_add_neg]
  refine add_le_add (add_le_add le_rfl (neg_le_abs _))
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ le_rfl) le_rfl) zero_le_two)
  exact (mul_le_mul_of_nonneg_left (hd s) (exp_pos _).le).trans
    ((mul_le_mul_of_nonneg_right (hx.trans (h.eighth j)) hD).trans_eq (mul_comm ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
