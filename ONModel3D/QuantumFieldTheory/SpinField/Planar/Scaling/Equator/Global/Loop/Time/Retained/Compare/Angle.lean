module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Reserve.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On the retained angular interval, the soft mask costs at most
the smoothing width divided by the hard cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Compare

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open Time.Solo Probe.Straight

variable {S : Finset Sweep.Site → ℝ} {M α p ε d v C t : ℝ}

open UniqueCFT.Selection.WingMotion

theorem mask_measurable (C p ε : ℝ) : Measurable (mask C p ε) :=
  (q_measurable measurable_const measurable_const measurable_id).sub
    ((cap_measurable measurable_const measurable_const measurable_id).const_mul _)

theorem mask_range (hC : 0 ≤ C) (hp : 0 < p) (he : ε ∈ Ioc (0:ℝ) 1)
    (hc : C*(p+ε^(1/12:ℝ)) ≤ 1/2) (θ : ℝ) (ht : θ ∈ Ioo 0 (π/2)) :
    mask C p ε θ ∈ Icc 0 1 := by
  have hq : 0 ≤ q p 1 θ := by have := ht.1; unfold q; positivity
  obtain ⟨h₁,h₂,_⟩ := Mask.bounds hC hp he hc ht.1
  exact ⟨(div_nonneg hq two_pos.le).trans h₁,h₂⟩

theorem mask_abs (hC : 0 ≤ C) (hp : 0 < p) (he : ε ∈ Ioc (0:ℝ) 1)
    (hc : C*(p+ε^(1/12:ℝ)) ≤ 1/2) (θ : ℝ) (ht : θ ∈ Ioo 0 (π/2)) :
    |mask C p ε θ| ≤ 1 := by
  have h := mask_range hC hp he hc θ ht
  rw [abs_of_nonneg h.1]
  exact h.2

theorem retain_le (hC : 0 ≤ C) (hp : 0 < p) (he : ε ∈ Ioc (0:ℝ) 1)
    (hc : C*(p+ε^(1/12:ℝ)) ≤ 1/2) (hd : 0 < d) (θ : ℝ) (ht : θ ∈ Ioo 0 (π/2)) :
    (1-ε/d)*retain (2*d) θ ≤ mask C p ε θ := by
  rw [retain,mul_div_cancel_left₀ _ two_ne_zero]
  split
  · rename_i h
    have ht' := (Mask.bounds hC hp he hc ht.1).2.2.trans
      (div_le_div_of_nonneg_left he.1.le hd h.le)
    rw [mul_one]
    linarith only [ht']
  rw [mul_zero]
  exact (mask_range hC hp he hc θ ht).1

theorem scaled_slope (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hC : 0 ≤ C) (hp : 0 < p) (he : ε ∈ Ioc (0:ℝ) 1)
    (hc : C*(p+ε^(1/12:ℝ)) ≤ 1/2) (hd : 0 < d) (u : ℝ) :
    (1-ε/d) * Probe.Straight.slope S d u ≤ signal S (mask C p ε) u := by
  have heq : Probe.Straight.slope S d u = signal S (retain (2*d)) u := by
    rw [Probe.Straight.Side.slope_profile hs hf hd.le,Reserve.retained _ (mul_pos two_pos hd),
      mul_div_cancel_left₀ _ two_ne_zero]
  rw [heq,signal,signal,← integral_const_mul]
  have hi := Profile.integrable hs (f := retain (2*d)) (retain_measurable measurable_const measurable_id)
    (B := 1) (fun θ _ => by rw [retain]; split <;> norm_num) u
  refine setIntegral_mono_on (hi.const_mul (1-ε/d))
    (Profile.integrable hs (mask_measurable C p ε) (mask_abs hC hp he hc) u) measurableSet_Ioo ?_
  intro θ hθ
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (retain_le hC hp he hc hd θ hθ)
    (mul_nonneg zero_le_two (charge_nonneg hs (exp_pos u)
      ⟨hθ.1,hθ.2.trans_le (half_le_self pi_pos.le)⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Compare
end
