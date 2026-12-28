module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Arm

/-! The cap slope and the arm secants are locally integrable before
any passage to the mesh limit. Their common majorant is the continuous
contact rate in the same lattice model. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open UniqueCFT.Entropy.Sweep.Inner.Saturation (armSecant)
open Window.Pulse
open Potential.Radial (armDifference shortfall)
open Front (core mask mask_valid core_mask)

variable {S : Finset Sweep.Site → ℝ} {M a v : ℝ} {m : ℝ → ℂ → ℝ} {ε : ℝ}

theorem ceiling_continuous (hs : StripEntropy S M) :
    Continuous (fun t => exp t * contactRate S (exp t)) :=
  continuous_exp.mul (continuous_iff_continuousAt.mpr fun t =>
    (hs.contactRate_continuousAt (exp_pos t)).comp (x := t) continuous_exp.continuousAt)

theorem reading_continuous (hs : StripEntropy S M) : Continuous (Tube.reading S) :=
  continuous_exp.mul (show Continuous (fun t => stripGap S (2*exp t)) from
    continuous_iff_continuousAt.mpr fun t => by
      have hx : ContinuousAt (fun s => 2*exp s) t := by fun_prop
      have ht := (hs.stripGap_continuousAt (mul_pos two_pos (exp_pos t))).comp (x := t) hx
      exact ht)

theorem secant_measurable (hs : StripEntropy S M) (hm : Mask m ε)
    (he : ∀ r, ∀ (u : ℝ) (z : ℂ), m r ((u:ℂ)+z) = m r z) (hv : 0 < v) :
    Measurable (fun t => armSecant (relativeContact S (exp t) (m (exp t))) v) := by
  let f (j : ℕ) (t : ℝ) := relativeContact S (exp t) (m (exp t)) v j / v
  have h (j : ℕ) : Measurable (f j) :=
    ((measurable_weightedContact S j v hm).comp measurable_exp).div_const _
  exact measurable_of_tendsto_metrizable h (tendsto_pi_nhds.mpr fun t =>
    (((relative_armLaw hs (exp_pos t) hm (he _)).tendsto_limit hv.le).comp
      tendsto_natCast_atTop_atTop).div_const _)

theorem bounded_integrable (hs : StripEntropy S M) {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ t, f t ∈ Icc 0 (exp t * contactRate S (exp t))) (t : ℝ) (k : ℕ) :
    IntegrableOn (fun s => f (t+s)) (Potential.band k) := by
  have hi := ((ceiling_continuous hs).comp
    (continuous_const.add continuous_id : Continuous (fun s => t+s))).continuousOn
      (s := Potential.band k)
  refine (hi.integrableOn_compact isCompact_Icc).mono_nonneg
    (hf.comp (measurable_const.add measurable_id)).aestronglyMeasurable
      (.of_forall fun s => (hb (t+s)).1) (.of_forall fun s => (hb (t+s)).2)

theorem secant_integrable (hs : StripEntropy S M) (hm : Mask m ε)
    (he : ∀ r, ∀ (u : ℝ) (z : ℂ), m r ((u:ℂ)+z) = m r z)
    (hv : 0 < v) (t : ℝ) (k : ℕ) :
    IntegrableOn (fun s => armSecant
      (relativeContact S (exp (t+s)) (m (exp (t+s)))) v) (Potential.band k) := by
  refine bounded_integrable hs (secant_measurable hs hm he hv) (fun s => ?_) t k
  have hh := relative_armLaw hs (exp_pos s) hm (he _)
  exact ⟨div_nonneg (hh.limit_nonneg hv.le) hv.le,(hh.ratio_le_slope hv).trans hh.slope_bound⟩

theorem loss_integrable (hs : StripEntropy S M) (ha : 0 ≤ a) (hv : 0 < v)
    (t : ℝ) (k : ℕ) :
    IntegrableOn (fun s => loss S a v (t+s)) (Potential.band k) :=
  secant_integrable hs (mask_valid ha).complement (fun _ _ _ => by rw [angleMask_add]) hv t k

theorem arm_integrable (hs : StripEntropy S M) (hv : 0 < v) (t : ℝ) (k : ℕ) :
    IntegrableOn (fun s => arm S v (t+s)) (Potential.band k) := by
  have hi := secant_integrable hs unitMask (angleMask_add _) hv t k
  simp only [armSecant,angleMask_one,armLimit_one hs (exp_pos _) hv.le] at hi
  simpa only [arm,Tube.arm,mul_comm v] using hi

theorem slope_measurable (hs : StripEntropy S M) (ha : 0 ≤ a) :
    Measurable (slope S a) := by
  have h : Measurable (fun x : ℝ × ℝ =>
      foldedWeight (mask a) x.2 * fullCharge S (exp x.1) x.2) :=
    ((measurable_foldedWeight (mask_valid ha)).comp measurable_snd).mul
      (measurable_fullCharge_params hs (measurable_exp.comp measurable_fst) measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem slope_integrable (hs : StripEntropy S M) (ha : 0 ≤ a) (t : ℝ) (k : ℕ) :
    IntegrableOn (fun s => slope S a (t+s)) (Potential.band k) := by
  refine bounded_integrable hs (slope_measurable hs ha) (fun s => ?_) t k
  rw [slope_eq hs ha]
  exact ⟨(front_law hs ha s).slope_nonneg,(front_law hs ha s).slope_bound⟩

theorem reading_integrable (hs : StripEntropy S M) (t : ℝ) (k : ℕ) :
    IntegrableOn (fun s => Tube.reading S (t+s)) (Potential.band k) :=
  ((reading_continuous hs).comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
    isCompact_Icc

theorem integrable (hs : StripEntropy S M) (v : ℝ) (hv : v ∈ Ioc (0:ℝ) 1) (t : ℝ) (k : ℕ) :
    IntegrableOn (armDifference (arm S) (Tube.reading S) v t) (Potential.band k) :=
  (arm_integrable hs hv.1 t k).sub (reading_integrable hs t k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight
end
