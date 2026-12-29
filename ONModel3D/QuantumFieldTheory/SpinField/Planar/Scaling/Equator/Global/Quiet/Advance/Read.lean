module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Cost
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Strip.Receipt
import Mathlib.Tactic.Linarith

/-! Observe both signed shoulders jointly with a variable chord.
The same product law handles the angular integral and its time cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open MeasureTheory Set Filter Real
open UniqueCFT.Geometry (Observed)
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Chord Loop.Probe

variable {S : Finset Sweep.Site → ℝ} {M a : ℝ} {ρ : ProbabilityMeasure ℝ}

private theorem on_left {ν : Measure ℝ} [IsFiniteMeasure ν] {μ : Measure (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} (hf : Observed μ f) :
    Observed (μ.prod ν) (fun z => f z.1) := by
  obtain ⟨C,hc⟩ := hf.bounded
  exact ⟨hf.measurable.comp measurable_fst,C,Measure.quasiMeasurePreserving_fst.ae hc⟩

theorem shoulders_joint (hs : StripEntropy S M)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2) (ha : 0 ≤ a) (T s ε : ℝ)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Observed ((product ρ T).prod ν)
      (fun z => shoulders S (ε*z.2) a (Loop.Probe.inner s z.1) (scale s z.1)) := by
  have hr := on_left (ν := ν) (observed_scale ρ T s)
  have hR := on_left (ν := ν) (observed_inner hρ T s)
  have hk : Observed (product ρ T) (fun z => (Loop.Probe.inner s z+scale s z)/scale s z) := by
    refine ⟨((observed_inner hρ T s).measurable.add (observed_scale ρ T s).measurable).div
      (observed_scale ρ T s).measurable,3,?_⟩
    filter_upwards [supports hρ T] with z hz
    have he : 0 < scale s z := exp_pos _
    rw [Loop.Probe.inner,← add_one_mul,mul_div_cancel_right₀ _ he.ne']
    exact abs_le.mpr ⟨by linarith only [hz.2.1],by linarith only [hz.2.2]⟩
  have hl := clip_observed
    (f := fun z => mixed S (scale s z.1) (Loop.Probe.inner s z.1) (ε*z.2))
    hs hr ha (measurable_mixed S (hr.measurable.comp measurable_fst)
      (hR.measurable.comp measurable_fst)
      ((measurable_snd.comp measurable_fst).const_mul ε) measurable_snd)
    (fun _ _ => TwoSided.pressure_bound hs.site ..)
  have hu := clip_observed
    (f := fun z => same S (scale s z.1) (Loop.Probe.inner s z.1+2*scale s z.1) (ε*z.2))
    hs hr ha (measurable_same S (hr.measurable.comp measurable_fst)
      ((hR.measurable.add (hr.measurable.const_mul 2)).comp measurable_fst)
      ((measurable_snd.comp measurable_fst).const_mul ε) measurable_snd)
    (fun _ _ => TwoSided.pressure_bound hs.site ..)
  exact ((Observed.const _ (2*π)).mul (on_left hk)).mul (hl.add hu)

private theorem weighted_shoulders (hs : StripEntropy S M)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2) (ha : 0 ≤ a) (T s : ℝ)
    (n : ℕ) (ε : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (fun z => Potential.cutoff T n z.1.1 *
      shoulders S (ε*z.2) a (Loop.Probe.inner s z.1) (scale s z.1)) ((product ρ T).prod ν) := by
  have h : Observed (product ρ T) (fun z => Potential.cutoff T n z.1) := by
    refine ⟨(Potential.cutoff_smooth T n).continuous.measurable.comp measurable_fst,1,?_⟩
    exact .of_forall fun z => (abs_of_nonneg (Potential.cutoff_range T n z.1).1).trans_le
      (Potential.cutoff_range T n z.1).2
  exact ((on_left h).mul (shoulders_joint hs hρ ha T s ε ν)).integrable

theorem readable (hs : StripEntropy S M)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2) (ha : 0 ≤ a) (T s : ℝ) (n : ℕ)
    (x y : ℝ) :
    IntervalIntegrable (fun b => test ρ T n s (shoulders S b a)) volume x y := by
  constructor <;> simpa only [one_mul,test,mean,IntegrableOn] using
    (weighted_shoulders hs hρ ha T s n 1 (volume.restrict (Ioc _ _))).integral_prod_right

theorem observed_swap (hs : StripEntropy S M)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2) (ha : 0 ≤ a) (T s x y ε : ℝ) :
    Observed (product ρ T) (fun z => ∫ b in Icc x y,
      shoulders S (ε*b) a (Loop.Probe.inner s z) (scale s z)) := by
  obtain ⟨hm,C,hc⟩ := shoulders_joint hs hρ ha T s ε (volume.restrict (Icc x y))
  refine ⟨hm.stronglyMeasurable.integral_prod_right.measurable,∫ _ in Icc x y, C,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hc] with z hz
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (integrable_const C) (hz.mono fun _ h => by
    rw [Real.norm_eq_abs]; exact h)

theorem swap (hs : StripEntropy S M)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2) (ha : 0 ≤ a) (T s : ℝ)
    (n : ℕ) (x y ε : ℝ) :
    (∫ b in Icc x y, test ρ T n s (shoulders S (ε*b) a)) =
      test ρ T n s (fun R r => ∫ b in Icc x y, shoulders S (ε*b) a R r) := by
  simp only [test,mean,← integral_const_mul]
  exact (integral_integral_swap (f := fun z b => Potential.cutoff T n z.1 *
    shoulders S (ε*b) a (Loop.Probe.inner s z) (scale s z))
    (weighted_shoulders hs hρ ha T s n ε (volume.restrict (Icc x y)))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
end
