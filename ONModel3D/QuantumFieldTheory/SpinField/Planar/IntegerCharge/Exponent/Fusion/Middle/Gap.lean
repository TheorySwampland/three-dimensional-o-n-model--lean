module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Setup

/-! Small successive ratios put both intermediate scales between the
same endpoints. The ratio of those two scales controls the error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle

open Filter
open Ordered (Gap)
open Window (Valid)
open Weak (End)
open scoped Topology

variable {ι : Type} {l : Filter ι} {p s t q : ι → ℝ} {A B C : End}

private theorem gap (H : ℝ) (ha : Tendsto (fun i => p i / s i) l A.F) :
    ∀ᶠ i in l, 0 < s i → Gap H (p i) (s i) := by
  have ht := (A.zero.comp ha).const_mul (16 * H^2)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const zero_lt_one] with i hi hs
  change 16 * H^2 * (p i / s i) ≤ 1 at hi
  rwa [← mul_div_assoc, div_le_iff₀ hs, one_mul] at hi

theorem Ratios.valid (hr : Ratios l p s t q A B C) (H : ℝ) :
    ∀ᶠ i in l, Valid H (p i) (s i) (q i) ∧ Valid H (p i) (t i) (q i) ∧
      Gap H (s i) (t i) := by
  filter_upwards [hr.pos, gap H hr.left, gap H hr.middle, gap H hr.right,
    (B.zero.comp hr.middle).eventually_le_const zero_lt_one] with i hi hps hst htq hle
  obtain ⟨_,hs,ht,hq⟩ := hi
  have he : s i ≤ t i := (div_le_iff₀ ht).mp hle |>.trans_eq (one_mul _)
  have hsq : Gap H (s i) (q i) :=
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 16 * H^2)).trans (htq hq)
  exact ⟨⟨hs,hps hs,hsq⟩, ⟨ht,le_trans (hps hs) he,htq hq⟩, hst ht⟩

theorem Ratios.loss (hr : Ratios l p s t q A B C) (Δ H M : ℝ) (hd : 0 < Δ) :
    Tendsto (fun i => Window.loss Δ H M (s i) (t i)) l (𝓝 0) := by
  have he := mul_pos zero_lt_two hd
  have ht := (B.zero.comp hr.middle).rpow_const (.inr he.le)
  rw [Real.zero_rpow he.ne'] at ht
  simpa only [Window.loss, Function.comp_apply, id_eq, mul_zero] using
    ht.const_mul (Ordered.charge Δ H M)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle
