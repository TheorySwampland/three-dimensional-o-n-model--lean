module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Turn.Price
public import UniqueCFT.Entropy.Roll.Secant

/-! The cost of the hard cut controls a positive term in addition
to the radial shortfall. It includes every shorter central angular
interval at half of the chosen arm length. -/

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

variable {S : Finset Sweep.Site → ℝ} {g : ℝ → ℝ → ℝ} {M a b v r : ℝ}

theorem core_anti (hs : StripEntropy S M) (hr : 0 < r) (hb : 0 ≤ b)
    (ha : b ≤ a) (hv : 0 ≤ v) : core S a v r ≤ core S b v r := by
  have hi : IntegrableOn (capCharge S r v) (Ioo b (π-b)) :=
    Integrable.of_bound (measurable_charge S r v).aestronglyMeasurable (r^2 * (2*M))
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact capCharge_abs_le hs.site ..)
  apply setIntegral_mono_set hi _ (Ioo_subset_Ioo ha (sub_le_sub_left ha π)).eventuallySubset
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
  exact capCharge_nonneg hs.submod hs.site hr hv (Front.central_subset hb hφ)

theorem core_secant (hs : StripEntropy S M) (ha : 0 ≤ a) (hv : 0 < v) (t : ℝ) :
    core S a (v/2) (exp t) ≤ 2 * (slope S a t + loss S a v t - arm S v t) := by
  have he := Roll.Guard.angle_secant hs (mask_valid ha) (exp_pos t) (half_pos hv)
  rw [mul_div_cancel₀ _ two_ne_zero] at he
  rw [core_mask S ha,← split hs ha hv.le,slope_eq hs ha,add_sub_add_right_eq_sub]
  exact he

theorem core_le (hs : StripEntropy S M) (g : ℝ → ℝ → ℝ)
    (hb : 0 < b) (ha : b/2 ≤ a) (hv : length b ≤ v) (t : ℝ) :
    core S a (v/2) (exp t) ≤ 2 *
      (g b t - (arm S v t - Tube.reading S t) + reserve S g b t) := by
  have hp := (length_pos hb).trans_le hv
  have hh := half_pos hb
  apply (core_anti hs (exp_pos t) hh.le ha (half_pos hp).le).trans
  apply (core_secant hs hh.le hp t).trans
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [reserve]
  linarith only [loss_anti hs hh.le (length_pos hb) hv t,
    le_max_left (slope S (b/2) t - Tube.reading S t - g b t) 0]

theorem window_le (hs : StripEntropy S M) (hb : 0 < b) (ha : b/2 ≤ a)
    (hv : length b ≤ v) {T : ℝ} {k : ℕ} (hT : T ≤ k) {t : ℝ}
    (hg : IntegrableOn (fun s => g b (t+s)) (Potential.band k)) :
    Turn.reading S T a (v/2) t ≤ 2 * ((∫ s in Potential.band k,
      g b (t+s) - armDifference (arm S) (Tube.reading S) v t s) +
        ∫ s in Potential.band k, reserve S g b (t+s)) := by
  let J := Potential.band k
  have hp := (length_pos hb).trans_le hv
  have hf : IntegrableOn (armDifference (arm S) (Tube.reading S) v t) J :=
    (arm_integrable hs hp t k).sub (reading_integrable hs t k)
  have hh : IntegrableOn (fun s => g b (t+s) - armDifference (arm S) (Tube.reading S) v t s) J :=
    hg.sub hf
  have hi := reserve_integrable hs hb hg
  rw [← integral_add hh hi,← integral_const_mul]
  have hsub : Ioc 0 T ⊆ J := Ioc_subset_Icc_self.trans
    (Icc_subset_Icc (neg_nonpos.mpr (Nat.cast_nonneg k)) hT)
  have hu := (hh.add hi).const_mul (2:ℝ)
  refine le_trans ?_ (setIntegral_mono_set hu ?_ hsub.eventuallySubset)
  · exact setIntegral_mono_on (Front.core_observed hs a (v/2) (Turn.window_scale t T)).integrable
      (hu.mono_measure (Measure.restrict_mono hsub le_rfl)) measurableSet_Ioc (fun s _ => core_le hs g hb ha hv (t+s))
  exact .of_forall fun s => (Front.core_nonneg hs ((half_pos hb).le.trans ha)
    (half_pos hp).le (exp_pos _)).trans (core_le hs g hb ha hv (t+s))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight
end
