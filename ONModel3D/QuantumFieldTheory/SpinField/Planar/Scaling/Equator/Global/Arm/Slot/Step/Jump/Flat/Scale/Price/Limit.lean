module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Price.Mean
import Mathlib.Tactic.Linarith

/-! The recentered endpoint profile applies at each of the
comparison angles. Integrating the signed displacement leaves just
the half-disk tail at a fixed fraction of the hinge distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Price

open MeasureTheory Filter Real Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner
open Incidence (W)

variable {S : Finset Sweep.Site → ℝ} {M K A B b k H T t p P N : ℝ}

theorem translation (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (ha : 0 < A) (hk : k ∈ Ioc (0:ℝ) (1/100)) (hp : p ∈ Ioo 0 k)
    {D : ℝ} (hd : ∀ᶠ P in atTop,
      D ≤ ∫ b in Ioo p k, ∫ t in Ioo (1/10:ℝ) (1/5), Total.average S A P b t) :
    D ≤ (k-p) * (1/10) * (100*A*Erase.tail S (A/4)) := by
  have hb' (b : ℝ) (hb : b ∈ Ioo p k) : b ∈ Ioc (0:ℝ) (1/100) :=
    ⟨hp.1.trans hb.1,hb.2.le.trans hk.2⟩
  refine upper (C := 100*A*Erase.tail S 0) hp.2.le (Total.average S A)
    (Total.measurable_average S A) ?_ ?_ hd
  · filter_upwards [eventually_ge_atTop (10*A)] with P hP
    intro b hb t ht
    have hu := Cap.data hs hf he hK hh ha (hb' b hb) (Ioo_subset_Icc_self ht)
    have hn : 10*A ≤ P/sin b := by
      rw [le_div_iff₀ (acute_sine (Near.acute (hb' b hb)))]
      have hh' : 0 ≤ 10*A := by linarith only [ha]
      exact (mul_le_of_le_one_right hh' (sin_le_one b)).trans hP
    exact Shift.uniform hs he hK hh ha hu hn
  intro b hb t ht ε hε
  have hu := Cap.data hs hf he hK hh ha (hb' b hb) (Ioo_subset_Icc_self ht)
  have hn : Tendsto (fun P : ℝ => P/sin b) atTop atTop :=
    tendsto_id.atTop_div_const (acute_sine (Near.acute (hb' b hb)))
  filter_upwards [hn.eventually (Shift.eventually hs he hK hh ha hu hε)] with P hP
  exact (le_abs_self _).trans hP

theorem positive_cut (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (ha : 0 < A) (hH : 0 < H) (hk : k ∈ Ioc (0:ℝ) (1/100))
    (hp : p ∈ Ioo 0 k) (hctl : Fee.Control S A B) :
    Total.cost S A H k ≤ A * (4 * sin p * Erase.tail S 0) + 22 * √k * B +
      100 * (k-p) * B := by
  let D := (Total.cost S A H k - A * (4 * sin p * Erase.tail S 0) - 22 * √k * B) / 10
  have hd : ∀ᶠ P in atTop, D ≤ ∫ b in Ioo p k,
      ∫ t in Ioo (1/10:ℝ) (1/5), Total.average S A P b t := by
    filter_upwards [eventually_ge_atTop H,eventually_ge_atTop (10*A)] with P hP hu
    have h := Total.bound hs hf he hK hh ha hH hk hp hctl hP hu
    unfold D
    linarith only [h]
  have ht := translation hs hf he hK hh ha hk hp hd
  unfold D at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hctl.tail (sub_nonneg.mpr hp.2.le)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Price
end
