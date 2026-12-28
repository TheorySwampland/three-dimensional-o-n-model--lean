module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Turn.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Mean

/-! Integrate the geometric comparison with the same window, ratio
law and cutoff as in the pressure measurement. The resulting estimate
is independent of the cutoff and of the particular ratio law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Turn

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Apron (tube' W window_tube' window_W)
open UniqueCFT.Entropy.Sweep.ArcLoop
open Front
open UniqueCFT.Geometry (angleWidth angleWidth_pos Observed)
open Potential (cutoff cutoff_range)

variable {T a w M : ℝ} {S : Finset Sweep.Site → ℝ} {ρ : ProbabilityMeasure ℝ}

theorem price_observed (hs : StripEntropy S M) (N L a w : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : Ω → ℝ} (hr : Observed μ r) :
    Observed μ (fun x => price S N L a w (r x)) := by
  have hb := bill_observed hs.site (window_W N L) L hr.measurable μ
  have hp := (core_observed hs a w hr).add
    ((Observed.const μ (1-cos a)⁻¹).mul ((hr.mul hr).mul hb))
  simpa only [price,sq] using hp

theorem integral_test (hs : StripEntropy S M)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2) (ha : 0 < a) (ha' : a ≤ π/2)
    (hw : 0 < w) (j : ℕ) (hl : 24 * exp T * Loop.arc (j+5) ≤ w) (n : ℕ) (s : ℝ) :
    test ρ T n s (fun R r => omitted S R r a j) ≤ 48 * angleWidth *
      ∫ u in Ioc 0 T, price S (exp s) (length s w) a w (exp (s+u)) := by
  let C := 48*angleWidth
  let L := length s w
  let f := fun u => price S (exp s) L a w (exp (s+u))
  have hr := observed_scale ρ T s
  have hp := weighted (omitted_observed hs (observed_inner hρ T s) hr ha' j) n
  have hh := (Observed.const (product ρ T) C).mul (price_observed hs (exp s) L a w hr)
  have he : (∫ z, C * f z.1 ∂product ρ T) = C * ∫ u in Ioc 0 T, f u := by
    rw [integral_const_mul,product,integral_fun_fst f,probReal_univ,one_smul]
  refine (integral_mono_ae hp hh.integrable ?_).trans_eq he
  filter_upwards [supports hρ T,gap hρ T s] with z hz hm
  have h₁ : exp s ≤ scale s z := exp_le_exp.mpr (le_add_of_nonneg_right hz.1.1)
  have h₂ : scale s z ≤ exp (s+T) := exp_le_exp.mpr (add_le_add le_rfl hz.1.2)
  have hd : inner s z + scale s z ≤ 3*scale s z := by
    rw [inner]
    linarith only [mul_lt_mul_of_pos_right hz.2.2 hm.pos]
  apply (mul_le_of_le_one_left (omitted_nonneg hm hs ⟨ha.le,ha'⟩ j) (cutoff_range T n z.1).2).trans
  exact omitted_le hs hm (exp_pos s) h₁ hd ha ha' (length_le hw.le h₁) j
    (length_ge hd h₂ (by omega) hl)

def reading (S : Finset Sweep.Site → ℝ) (T a w s : ℝ) :=
  ∫ u in Ioc 0 T, core S a w (exp (s+u))

theorem window_scale (s T : ℝ) :
    Observed (volume.restrict (Ioc 0 T)) (fun u => exp (s+u)) := by
  refine ⟨measurable_exp.comp (measurable_const.add measurable_id),exp (s+T),?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (add_le_add le_rfl hu.2)

theorem integral_price (hs : StripEntropy S M) (s T a w L : ℝ) :
    (∫ u in Ioc 0 T, price S (exp s) L a w (exp (s+u))) =
      reading S T a w s + (1-cos a)⁻¹ *
        ∫ u in Ioc 0 T, exp (s+u)^2 * bill S (W (exp s) L) L (exp (s+u)) := by
  have hr := window_scale s T
  have hb := bill_observed hs.site (window_W (exp s) L) L hr.measurable (volume.restrict (Ioc 0 T))
  have he := (((hr.mul hr).mul hb).integrable.const_mul (1-cos a)⁻¹)
  simp only [price,reading,sq,integral_add (core_observed hs a w hr).integrable he,
    integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Turn
end
