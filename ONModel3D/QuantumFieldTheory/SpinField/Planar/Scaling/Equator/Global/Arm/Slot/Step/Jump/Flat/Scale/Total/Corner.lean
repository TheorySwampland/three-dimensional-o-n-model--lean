module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Total.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Measurable.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Fee.Definition
import Mathlib.Tactic.Linarith

/-! Average over the comparison angles at a fixed terminal length.
The integral of the fixed-angle work is controlled by the right
wall estimate. The signed translation stays in the resulting bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Total

open MeasureTheory Filter Real Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner
open Incidence (W)

variable {S : Finset Sweep.Site → ℝ} {M K A B b k H T t p P N : ℝ}

theorem bend_integrable (hs : SiteBound S M) (hn : 0 < N) (A b : ℝ) :
    IntegrableOn (bend S A b N) (Ioo (1/10:ℝ) (1/5)) := by
  have hm : Measurable (bend S A b N) := Scale.Measure.angular S b A N
  refine Integrable.of_bound hm.aestronglyMeasurable (N*(M+M)*N) (.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  exact bend_bound hs A b t hn

theorem shift_integrableOn (hs : SiteBound S M) (ha : 0 < A) (hn : 2*A ≤ N) (b : ℝ) :
    IntegrableOn (shift S A b N) (Ioo (1/10:ℝ) (1/5)) := by
  have hm : Measurable (shift S A b N) :=
    Scale.Measure.row S A (measurable_const (a := b)) measurable_id' (measurable_const (a := N))
  refine Integrable.of_bound hm.aestronglyMeasurable (N*(M+M)*N) (.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  exact shift_bound hs ha hn le_rfl b t

theorem far_bound (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (ha : 0 < A) (hb : b ∈ Ioc (0:ℝ) (1/100)) (hN : 4*A ≤ N*sin b)
    (hctl : Fee.Control S A B) :
    far S A b N ≤ 10 * (B / √b) + 10 * ∫ t in Ioo (1/10:ℝ) (1/5), shift S A b N t := by
  have hu := length_le ha hN hb
  have hn := (mul_pos two_pos ha).trans_le hu
  have h₁ := bend_integrable hs.site hn A b
  have h₂ := shift_integrableOn hs.site ha hu b
  obtain ⟨Y,hY,hi,hy⟩ := hctl.far b hb
  have hp : (∫ t in Ioo (1/10:ℝ) (1/5), bend S A b N t) ≤ B / √b :=
    (Angle.bound hs hf he hK hh ha hb hn hY hi).trans hy
  have h₃ : (∫ _ in Ioo (1/10:ℝ) (1/5), far S A b N) ≤
      ∫ t in Ioo (1/10:ℝ) (1/5), bend S A b N t + shift S A b N t :=
    setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne) (h₁.add h₂)
      measurableSet_Ioo (fun _ ht => compare hs ha hb (Ioo_subset_Icc_self ht) hN)
  rw [setIntegral_const,Real.volume_real_Ioo,smul_eq_mul,integral_add h₁ h₂] at h₃
  norm_num at h₃
  linarith only [h₃,hp]

theorem row_bound (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (ha : 0 < A) (hH : 10*A ≤ H) (hb : b ∈ Ioc (0:ℝ) (1/100)) (hctl : Fee.Control S A B) :
    Near.row S H A b ≤ 11 * (B / √b) +
      10 * ∫ t in Ioo (1/10:ℝ) (1/5), shift S A b (H/sin b) t := by
  have hu := acute_sine (Near.acute hb)
  have hp : 4*A ≤ H/sin b * sin b := by
    rw [div_mul_cancel₀ _ hu.ne']
    linarith only [ha,hH]
  have hn := length_le ha hp hb
  have hi := Near.weight le_rfl ((Near.ray_integrable hs.site b A (H/sin b) b 0 (H/sin b)).sub
    (Near.ray_integrable hs.site b (2*A) (H/sin b) b 0 (H/sin b)))
  simp only [Pi.sub_apply] at hi
  have h₁ := (Near.bound hs hf he hK hh ha hH hb).trans
    (hctl.near b hb H (by linarith only [hH,ha]))
  have h₂ := far_bound hs hf he hK hh ha hb hp hctl
  rw [Near.row,← Erase.split (mul_pos two_pos ha).le hn hi]
  exact (add_le_add h₁ h₂).trans (by linarith only)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Total
end
