module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Total.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Fee.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Window
import Mathlib.Tactic.Linarith

/-! For positive lower angle and a fixed range of heights all
observed lengths are bounded. This gives absolute integrability before
exchanging the height and angle integrals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Total

open MeasureTheory Filter Real Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner
open Incidence (W)

variable {S : Finset Sweep.Site → ℝ} {M K A B b k H T t p P N : ℝ}

def correction (S : Finset Sweep.Site → ℝ) (A H b t : ℝ) :=
  shift S A b (H/sin b) t

theorem measurable_correction (S : Finset Sweep.Site → ℝ) (A : ℝ) :
    Measurable (fun w : ℝ × ℝ × ℝ => correction S A w.1 w.2.1 w.2.2) := by
  have hb : Measurable (fun w : ℝ × ℝ × ℝ => w.2.1) := measurable_fst.comp measurable_snd
  have ht : Measurable (fun w : ℝ × ℝ × ℝ => w.2.2) := measurable_snd.comp measurable_snd
  have hn : Measurable (fun w : ℝ × ℝ × ℝ => w.1 / sin w.2.1) :=
    measurable_fst.div (continuous_sin.measurable.comp hb)
  exact Scale.Measure.row S A hb ht hn

theorem correction_bound (hs : SiteBound S M) (ha : 0 < A) (hp : 0 < p)
    (hk : k ∈ Ioc (0:ℝ) (1/100)) (hH : 10*A ≤ H) (hP : H ≤ 2*P)
    (hb : b ∈ Ioo p k) (t : ℝ) :
    |correction S A H b t| ≤ (2*P/sin p)*(M+M)*(2*P/sin p) := by
  have hu := Near.acute hk
  have hp' := hp.trans hb.1
  have hk' := hb.2.trans hu.2
  have h₁ : 0 < sin p := acute_sine ⟨hp,hb.1.trans hk'⟩
  have h₂ : 0 < sin b := acute_sine ⟨hp',hk'⟩
  have hn : 2*A ≤ H/sin b := by
    rw [le_div_iff₀ h₂]
    linarith only [ha,hH,mul_le_mul_of_nonneg_left (sin_le_one b) ha.le]
  have hsin : sin p ≤ sin b := monotoneOn_sin
    ⟨((neg_lt_zero.mpr pi_div_two_pos).trans hp).le,(hb.1.trans hk').le⟩
    ⟨((neg_lt_zero.mpr pi_div_two_pos).trans hp').le,hk'.le⟩ hb.1.le
  have hv : H/sin b ≤ 2*P/sin p :=
    (div_le_div_of_nonneg_left (by linarith only [ha,hH] : 0 ≤ H) h₁ hsin).trans
      (div_le_div_of_nonneg_right hP h₁.le)
  exact shift_bound hs ha hn hv b t

theorem correction_integrable (hs : SiteBound S M) (ha : 0 < A) (hp : 0 < p)
    (hk : k ∈ Ioc (0:ℝ) (1/100)) (hH : 10*A ≤ H) :
    IntegrableOn (fun b => ∫ t in Ioo (1/10:ℝ) (1/5), correction S A H b t)
      (Ioo p k) := by
  have hm : Measurable (Function.uncurry (correction S A H)) := by
    have hn : Measurable (fun w : ℝ × ℝ => H / sin w.1) :=
      measurable_const.div (continuous_sin.measurable.comp measurable_fst)
    have ht := Scale.Measure.row S A measurable_fst measurable_snd hn
    exact ht
  have hP : H ≤ 2*H := by linarith only [ha,hH]
  exact Scale.Window.outer (correction S A H) hm
    (fun _ hb t _ => correction_bound hs ha hp hk hH hP hb t)

theorem integrate (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (ha : 0 < A) (hH : 10*A ≤ H) (hk : k ∈ Ioc (0:ℝ) (1/100))
    (hp : p ∈ Ioo 0 k) (hctl : Fee.Control S A B) :
    (∫ b in Ioo p k, Near.row S H A b) ≤ 22 * √k * B +
      10 * ∫ b in Ioo p k, ∫ t in Ioo (1/10:ℝ) (1/5), correction S A H b t := by
  have hpos : 0 < H := by linarith only [ha,hH]
  have h₀ : Ioo p k ⊆ Ioo 0 k := Ioo_subset_Ioo_left hp.1.le
  obtain ⟨hi,hm⟩ := Fee.kernel hk.1 B
  have hu : (∫ b in Ioo p k, B / √b) ≤ 2*√k*B := by
    rw [← hm]
    exact setIntegral_mono_set hi
      (.of_forall fun _ => div_nonneg hctl.nonneg (sqrt_nonneg _))
      (.of_forall fun _ h => h₀ h)
  have hc := (correction_integrable hs.site ha hp.1 hk hH).const_mul 10
  have hv := (hi.mono_set h₀).const_mul 11
  have hr := (Near.full hs he hK hh ha hpos hk).1.mono_set h₀
  have hx : (∫ b in Ioo p k, Near.row S H A b) ≤ ∫ b in Ioo p k, 11 * (B / √b) +
      10 * ∫ t in Ioo (1/10:ℝ) (1/5), correction S A H b t :=
    setIntegral_mono_on hr (hv.add hc) measurableSet_Ioo
      fun b hb => row_bound hs hf he hK hh ha hH ⟨hp.1.trans hb.1,hb.2.le.trans hk.2⟩ hctl
  rw [integral_add hv hc,integral_const_mul,integral_const_mul] at hx
  linarith only [hx,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Total
end
