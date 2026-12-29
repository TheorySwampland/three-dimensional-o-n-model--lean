module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Price.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! The one-wall cost gains a square root of the angle. The
upper cut is arbitrary and is held fixed while sending the lower
cut to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Price

open MeasureTheory Filter Real Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner
open Incidence (W)

variable {S : Finset Sweep.Site → ℝ} {M K A B b k H T t p P N : ℝ}

theorem sharp (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (ha : 0 < A) (hH : 0 < H) (hk : k ∈ Ioc (0:ℝ) (1/100)) (hctl : Fee.Control S A B) :
    (∫ b in Ioo 0 k, Near.row S H A b) ≤ 122 * √k * B := by
  let f := fun p : ℝ =>
    A * (4 * sin p * Erase.tail S 0) + 22 * √k * B + 100 * (k-p) * B
  have hc : Continuous f := by unfold f; fun_prop
  have hu : Total.cost S A H k ≤ f 0 := by
    refine ge_of_tendsto (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto ?_
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hk.1).filter_mono nhdsWithin_le_nhds] with p hp h
    exact positive_cut hs hf he hK hh ha hH hk ⟨hp,h⟩ hctl
  simp only [f,sin_zero,mul_zero,zero_mul,zero_add,sub_zero] at hu
  have hv : k ≤ √k := by
    have h₁ := sqrt_le_one.mpr (by linarith only [hk.2] : k ≤ 1)
    have h₂ := mul_le_of_le_one_right (sqrt_nonneg k) h₁
    rwa [← sq,sq_sqrt hk.1.le] at h₂
  change Total.cost S A H k ≤ _
  linarith only [hu,mul_le_mul_of_nonneg_right hv hctl.nonneg]

theorem bound (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (ha : 0 < A) (hH : 0 < H) (hk : k ∈ Ioc (0:ℝ) (1/100)) (hctl : Fee.Control S A B) :
    (∫ b in Ioo 0 k, Near.row S H A b) ≤ 1000 * √k * B :=
  (sharp hs hf he hK hh ha hH hk hctl).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (sqrt_nonneg k)) hctl.nonneg)

theorem eventually (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (ha : 0 < A) (hH : 0 < H) (hk : k ∈ Ioc (0:ℝ) (1/100))
    (hctl : Fee.Control S A B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, W S T H 0 A (2*A) (Path.straight k) ≤ 1000 * √k * B + ε :=
  (Near.full hs he hK hh ha hH hk).2.eventually_le_const
    ((bound hs hf he hK hh ha hH hk hctl).trans_lt (lt_add_of_pos_right _ hε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Price
end
