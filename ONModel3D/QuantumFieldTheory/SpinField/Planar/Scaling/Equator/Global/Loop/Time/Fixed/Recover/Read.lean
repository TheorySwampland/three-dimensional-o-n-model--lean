module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Integral

/-! The angular readout on two real radii. The two shoulder integrals
use the same opening label and the actual lattice pressures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Recover

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

/-- The two disk remainders with their common strip contribution removed. -/
def baseline (S : Finset Sweep.Site → ℝ) (R r : ℝ) :=
  diskRemainder S R + diskRemainder S (R+2*r) -
    2*π*((R+r)/r)*(straightLog S (log r)-pairLog S (log r))

/-- Average the two-shoulder readout over the fixed band of aperture labels. -/
def read (S : Finset Sweep.Site → ℝ) (x a R r : ℝ) :=
  ∫ z in Icc (1/32:ℝ) (1/16), baseline S R r + Quiet.shoulders S (exp x*z) a R r

variable {S : Finset Sweep.Site → ℝ} {M a : ℝ}

private theorem disk_measurable (hs : StripEntropy S M) : Measurable (diskRemainder S) := by
  classical
  let f (r : ℝ) := diskCost S 0 - π*stripCeiling S*r
  have hf : Continuous f := continuous_const.sub (continuous_const.mul continuous_id)
  have hc : ContinuousOn (diskRemainder S) (Ioi 0) := fun _ hr =>
    (hs.diskRemainder_deriv hr).continuousAt.continuousWithinAt
  convert hc.measurable_piecewise hf.continuousOn measurableSet_Ioi using 1
  ext r
  by_cases hr : r ∈ Ioi (0:ℝ)
  · exact (piecewise_eq_of_mem _ _ _ hr).symm
  rw [piecewise_eq_of_notMem _ _ _ hr]
  have hr' : r ≤ 0 := le_of_not_gt hr
  change diskRemainder S r = diskCost S 0 - π*stripCeiling S*r
  simp only [diskRemainder,diskCost,Metric.ball_eq_empty.mpr hr',Metric.ball_eq_empty.mpr le_rfl]

theorem baseline_measurable (hs : StripEntropy S M) : Measurable (Function.uncurry (baseline S)) := by
  have hd := disk_measurable hs
  have hg : Measurable (fun z : ℝ × ℝ => straightLog S (log z.2)-pairLog S (log z.2)) :=
    ((Probe.Straight.ceiling_continuous hs).measurable.comp (measurable_log.comp measurable_snd)).sub
      ((Probe.Straight.reading_continuous hs).measurable.comp (measurable_log.comp measurable_snd))
  exact ((hd.comp measurable_fst).add
    (hd.comp (measurable_fst.add (measurable_snd.const_mul 2)))).sub
      ((measurable_const.mul ((measurable_fst.add measurable_snd).div measurable_snd)).mul hg)

private theorem clip_measurable {Ω : Type*} [MeasurableSpace Ω] {r : Ω → ℝ}
    {f : Ω → ℝ → ℝ} (hs : StripEntropy S M) (ha : 0 ≤ a) (hr : Measurable r)
    (hf : Measurable (Function.uncurry f)) : Measurable (fun z => clip S (r z) a (f z)) := by
  simp only [clip, intervalIntegral.integral_of_le ha]
  apply (hr.pow_const 2).mul
  have hroot : Measurable (fun q : Ω × ℝ => rootMean S (r q.1)) :=
    (rootMean_antitone hs.submod hs.site).measurable.comp (hr.comp measurable_fst)
  have h := (measurable_sin.comp measurable_snd).mul (hroot.sub hf)
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem read_measurable (hs : StripEntropy S M) (ha : 0 ≤ a) (x : ℝ) :
    Measurable (Function.uncurry (read S x a)) := by
  let Ω := (ℝ × ℝ) × ℝ
  let r (q : Ω) := q.1.2
  let R (q : Ω) := q.1.1
  let b (q : Ω) := exp x*q.2
  have hr : Measurable r := measurable_snd.comp measurable_fst
  have hR : Measurable R := measurable_fst.comp measurable_fst
  have hb : Measurable b := measurable_snd.const_mul _
  have hi := clip_measurable (f := fun q => Quiet.Chord.mixed S (r q) (R q) (b q)) hs ha hr
    (Quiet.Chord.measurable_mixed S (hr.comp measurable_fst) (hR.comp measurable_fst)
      (hb.comp measurable_fst) measurable_snd)
  have ho := clip_measurable (f := fun q => Quiet.Chord.same S (r q) (R q+2*r q) (b q)) hs ha hr
    (Quiet.Chord.measurable_same S (hr.comp measurable_fst) ((hR.add (hr.const_mul 2)).comp measurable_fst)
      (hb.comp measurable_fst) measurable_snd)
  have h : Measurable (fun q : Ω => baseline S (R q) (r q) + Quiet.shoulders S (b q) a (R q) (r q)) :=
    ((baseline_measurable hs).comp measurable_fst).add
      ((measurable_const.mul ((hR.add hr).div hr)).mul (hi.add ho))
  exact h.stronglyMeasurable.integral_prod_right.measurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Recover
end
