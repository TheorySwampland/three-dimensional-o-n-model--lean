module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Total.Rectangle
import Mathlib.Tactic.Linarith

/-! Every higher cut dominates the chosen action. Average the
signed correction over these cuts before passing to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Total

open MeasureTheory Filter Real Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner
open Incidence (W)

variable {S : Finset Sweep.Site → ℝ} {M K A B b k H T t p P N : ℝ}

theorem heights (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (ha : 0 < A) (hH : 0 < H) (hk : k ∈ Ioc (0:ℝ) (1/100))
    (hp : p ∈ Ioo 0 k) (hctl : Fee.Control S A B) (hP : H ≤ P) (hu : 10*A ≤ P) :
    cost S A H k ≤ A * (4 * sin p * Erase.tail S 0) + 22 * √k * B +
      10 * ∫ b in Ioo p k, ∫ t in Ioo (1/10:ℝ) (1/5),
        (∫ y in Ioo P (2*P), correction S A y b t) / P := by
  let D := (cost S A H k - A * (4 * sin p * Erase.tail S 0) - 22 * √k * B) / 10
  have h₁ (y : ℝ) (hy : y ∈ Ioo P (2*P)) :
      D ≤ ∫ b in Ioo p k, ∫ t in Ioo (1/10:ℝ) (1/5), correction S A y b t := by
    have h₀ := truncate hs he hK hh ha hH (hP.trans hy.1.le) hk hp
    have ht := integrate hs hf he hK hh ha (hu.trans hy.1.le) hk hp hctl
    unfold D
    linarith only [h₀,ht]
  have h₂ := Scale.Window.average (hH.trans_le hP) (correction S A)
    (measurable_correction S A)
    (fun y hy b hb t _ => correction_bound hs.site ha hp.1 hk (hu.trans hy.1.le)
      hy.2.le hb t) h₁
  unfold D at h₂
  linarith only [h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Total
end
