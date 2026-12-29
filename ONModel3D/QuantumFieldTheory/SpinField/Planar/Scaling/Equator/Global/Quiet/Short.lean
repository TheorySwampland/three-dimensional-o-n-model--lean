module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Turn.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Integral
import Mathlib.Tactic.Linarith

/-! The short central arc needs only one-sided estimates on signed
window integrals. The strip reading cancels before any limit is taken. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)
open Loop Loop.Probe Loop.Probe.Straight Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M T C D d a β v w : ℝ} {k : ℕ}

/-- Shorten the tested arm while keeping its lower secant estimate
at a fixed length. This leaves the cut angle free to tend to zero. -/
theorem straight_bound (hs : StripEntropy S M)
    (hD : ∀ t, Tube.reading S t ≤ D) (hT : T ≤ k)
    (hβ : 0 < β) (ha : β/2 ≤ a) (hw : 0 < w) (hv : 2*w ≤ v)
    (hc : ∀ t, slope S (β/2) t ≤ freeSlope S β t + Tube.reading S t +
      β * Tube.reading S t + 4 * Side.debit S β t) (t : ℝ) :
    Turn.reading S T a w t ≤ 2 * (
      (∫ s in Potential.band k, freeSlope S β (t+s)) +
      (∫ s in Potential.band k, Tube.reading S (t+s) - arm S v (t+s)) +
      volume.real (Potential.band k) * (β * D) +
      4 * (∫ s in Potential.band k, Side.debit S β (t+s)) +
      (∫ s in Potential.band k, loss S (β/2) (2*w) (t+s))) := by
  have hp := mul_pos two_pos hw
  have hf := Radial.slope_local hs β t k
  have hi : IntegrableOn (fun s => Tube.reading S (t+s) - arm S v (t+s)) (Potential.band k) :=
    (reading_integrable hs t k).sub (arm_integrable hs (hp.trans_le hv) t k)
  have hj : IntegrableOn (fun _ => β * D) (Potential.band k) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hu := (Side.debit_integrable hs β t k).const_mul (4 : ℝ)
  have hl := loss_integrable hs (half_pos hβ).le hp t k
  let f := fun s => 2 * (freeSlope S β (t+s) + (Tube.reading S (t+s) - arm S v (t+s)) +
    β * D + 4 * Side.debit S β (t+s) + loss S (β/2) (2*w) (t+s))
  have hh : IntegrableOn f (Potential.band k) :=
    ((((hf.add hi).add hj).add hu).add hl).const_mul _
  have hle (s : ℝ) : Front.core S a w (exp (t+s)) ≤ f s := by
    have he := core_secant hs (half_pos hβ).le hp (t+s)
    rw [mul_div_cancel_left₀ _ two_ne_zero] at he
    refine (core_anti hs (exp_pos _) (half_pos hβ).le ha hw.le).trans (he.trans ?_)
    unfold f
    linarith only [hc (t+s), arm_anti hs hp hv (t+s),
      mul_le_mul_of_nonneg_left (hD (t+s)) hβ.le]
  have hsub : Ioc 0 T ⊆ Potential.band k := Ioc_subset_Icc_self.trans
    (Icc_subset_Icc (neg_nonpos.mpr (Nat.cast_nonneg k)) hT)
  have hnon (s : ℝ) : 0 ≤ f s :=
    (Front.core_nonneg hs ((half_pos hβ).le.trans ha) hw.le (exp_pos _)).trans (hle s)
  refine (setIntegral_mono_on (Front.core_observed hs a w (Turn.window_scale t T)).integrable
    (hh.mono_set hsub) measurableSet_Ioc (fun s _ => hle s)).trans ?_
  refine (setIntegral_mono_set hh (.of_forall hnon) hsub.eventuallySubset).trans_eq ?_
  have h₁ : IntegrableOn (fun s => freeSlope S β (t+s) +
      (Tube.reading S (t+s) - arm S v (t+s))) (Potential.band k) := hf.add hi
  have h₂ : IntegrableOn (fun s => freeSlope S β (t+s) +
      (Tube.reading S (t+s) - arm S v (t+s)) + β * D) (Potential.band k) := h₁.add hj
  have h₃ : IntegrableOn (fun s => freeSlope S β (t+s) +
      (Tube.reading S (t+s) - arm S v (t+s)) + β * D + 4 * Side.debit S β (t+s))
      (Potential.band k) := h₂.add hu
  unfold f
  rw [integral_const_mul, integral_add h₃ hl,
    integral_add h₂ hu, integral_add h₁ hj,
    integral_add hf hi, setIntegral_const, smul_eq_mul, integral_const_mul]

/-- On a quiet realization first choose an arm at a sampled length,
then any shorter test, then an aperture. No rate in the arm length is
needed for the discarded angles. -/
theorem straight (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hc : BufferedExterior S C d)
    (hx : ∀ᶠ t in atTop, Tube.reading S t ≤ D) {b t : ℕ → ℝ}
    {B : ℝ} (hb : Potential.Aperture b B) (hT : T ≤ k)
    (hv : ∀ ε > (0:ℝ), ∃ v > (0:ℝ), ∀ᶠ i in atTop,
      (∫ s in Potential.band k, Tube.reading S (t i+s) - arm S v (t i+s)) ≤ ε)
    (hg : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in atTop,
      (∫ s in Potential.band k, freeSlope S (b j) (t i+s)) ≤ ε)
    (hu : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in atTop,
      (∫ s in Potential.band k, Side.debit S (b j) (t i+s)) ≤ ε)
    (hl : ∀ w > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in atTop,
      (∫ s in Potential.band k, loss S (b j/2) w (t i+s)) ≤ ε)
    (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop, Turn.reading S T a w (t i) ≤ ε := by
  obtain ⟨H, _, hH⟩ := strip_bound hs hx
  have hδ : 0 < ε/16 := by positivity
  obtain ⟨v, hv₀, hv'⟩ := hv _ hδ
  have h₀ := hb.small.mono_right nhdsWithin_le_nhds
  have hcost := (h₀.mul_const H).const_mul (volume.real (Potential.band k))
  rw [zero_mul, mul_zero] at hcost
  filter_upwards [Ioc_mem_nhdsGT (half_pos hv₀)] with w hw
  obtain ⟨j, hj, hβ, hpay, h₁, h₂, h₃⟩ := ((Side.comparison hs hf he hc hb).and
    ((h₀.eventually_le_const ha).and ((hcost.eventually_le_const hδ).and
      ((hg _ hδ).and ((hu _ hδ).and (hl _ (mul_pos two_pos hw.1) _ hδ)))))).exists
  have hp := (hb.valid j).1
  have ha' := (half_le_self hp.le).trans hβ
  have hw' : 2*w ≤ v := by linarith only [hw.2]
  filter_upwards [hv', h₁, h₂, h₃] with i hi hi₁ hi₂ hi₃
  refine (straight_bound hs hH hT hp ha' hw.1 hw' hj (t i)).trans ?_
  linarith only [hi, hi₁, hi₂, hi₃, hpay]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
