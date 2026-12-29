module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Aperture
public import UniqueCFT.Selection.PotentialPair

/-! Both pressure readings are taken on the same pair of shoulders.
The opposite shoulder adds nonnegative work, and averaging the
opening preserves the two disk terms. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {M B : ℝ} {b : ℕ → ℝ}

theorem nonneg (hs : StripEntropy S M) (hg : Shoulder.Balance S B)
    (hb : Potential.Aperture b B) (j : ℕ) (t u : ℝ) :
    0 ≤ Shoulder.payment S (exp t) (exp u) (b j) :=
  UniqueCFT.Selection.WingMotion.payment_nonneg hs (exp_pos t) _ (hb.valid j).1
    ((hb.valid j).2.trans_lt hg.angle)

theorem disks (hs : StripEntropy S M) (hg : Shoulder.Balance S B)
    {β : ℝ} (hβ : β ∈ Ioc 0 B) (t u : ℝ) :
    (diskLog S t + diskLog S u) / 2 ≤ Radial.mean S β t u := by
  have h := Radial.sector hs hg
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.positive.le).mp
    (h.integrable t u)
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hβ.1.le).mpr
    (hi.mono_set (Ioc_subset_Ioc_right hβ.2))
  apply le_of_mul_le_mul_left _ hβ.1
  rw [h.mean β hβ]
  have hd := intervalIntegral.integral_mono_on hβ.1.le
    (intervalIntegrable_const (c := (diskLog S t + diskLog S u) / 2)) hj
    (fun v _ => le_add_of_nonneg_right
      (mul_nonneg (mul_pos pi_pos (add_pos (exp_pos t) (exp_pos u))).le
        (Shoulder.nonneg hs.submod hs.site (exp t) (exp u) v)))
  rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hd

theorem disk (hs : StripEntropy S M) (hg : Shoulder.Balance S B)
    (hb : Potential.Aperture b B) (t : ℝ) : diskLog S t ≤ Radial.mean S (b 0) t t := by
  simpa only [add_self_div_two] using disks hs hg (hb.valid 0) t t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation
