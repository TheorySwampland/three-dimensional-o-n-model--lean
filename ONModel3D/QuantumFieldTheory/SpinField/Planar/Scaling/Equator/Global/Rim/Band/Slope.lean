module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Band.Slope.Compare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Enlargement of the far wall by the slope interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Band

open MeasureTheory Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Jump

variable {S : Finset Sweep.Site → ℝ} {M r d q t H W : ℝ} {E : Set ℂ}

private theorem cover (hr : 0 < r) (hd : d ∈ Ioc (0:ℝ) (1/2))
    (ht : |t| ≤ d/256) (hH : H ∈ Icc (r/3) r) :
    ∀ᵐ z ∂(volume : Measure ℂ), z ∈ loose r d q t H → z ∈ far r q := by
  filter_upwards [Flat.Force.avoid_re 0] with z hz
  rintro ⟨⟨hx,hx',hy,hy'⟩,h⟩
  have hx₀ : -4*r < z.re := by
    linarith only [hx,hr,mul_le_mul_of_nonneg_right hd.2 hr.le]
  have ht₀ : -(1/4:ℝ) ≤ t := by linarith only [(abs_le.mp ht).1,hd.2]
  have hm := mul_le_mul_of_nonpos_right ht₀ hx'
  exact ⟨hx₀,lt_of_le_of_ne hx' hz,by linarith only [hy,hH.2,hr],
    by linarith only [hy',hm,hx₀,hr],h⟩

private theorem opening (hr : 0 < r) (hd : 0 < d) (hq : 0 < q)
    (hx : ∀ z ∈ E, d*r/2 ≤ z.re ∧ z.re < W ∧ -H < z.im ∧ |z.im - t*z.re| ≤ 2*q*r)
    (z : ℂ) (hz : z ∈ E) :
    z ∉ wall W (t-16*q/d) H ∧ z ∈ wall W (t+16*q/d) H := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hx z hz
  have hp : 0 < z.re := lt_of_lt_of_le (by positivity) h₁
  have hΔ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 16*q/d by positivity)
  rw [show 16*q/d*(d*r/2) = 8*q*r by field_simp; norm_num] at hΔ
  have hp' := mul_pos hq hr
  constructor
  · rintro ⟨_,_,_,hy⟩
    linarith only [hy,(abs_le.mp h₄).1,hΔ,hp']
  exact ⟨hp,h₂,h₃,by linarith only [(abs_le.mp h₄).2,hΔ,hp']⟩

/-- Both orientations of the test fit strictly between the two tilted
lines, so the same increment pays for either orientation. -/
theorem slope (hs : StripEntropy S M) (hr : 0 < r) (hd : d ∈ Ioc (0:ℝ) (1/2))
    (hq : 0 < q) (_hδ : 16*q/d ≤ d/256) (ht : |t| ≤ d/256)
    (hH : H ∈ Icc (r/3) r) (_hW : W ∈ Icc r (5*r)) {E : Set ℂ}
    (hw : Sweep.Window E)
    (hx : ∀ z ∈ E, d*r/2 ≤ z.re ∧ z.re < W ∧ -H < z.im ∧ |z.im - t*z.re| ≤ 2*q*r)
    (_hsign : (∀ z ∈ E, t*z.re ≤ z.im) ∨ (∀ z ∈ E, z.im < t*z.re)) :
    Move.debit S E (wall W t H) (loose r d q t H) ≤
      flank S r q W (t+16*q/d) H - flank S r q W (t-16*q/d) H := by
  have hΔ : 0 ≤ 16*q/d := div_nonneg (by positivity) hd.1.le
  refine bracket hs.submod hw ((window_wall ..).sdiff hw) (window_loose ..)
    (window_far ..) (window_wall ..) (window_wall ..) ?_ ?_ ?_ (cover hr hd ht hH)
  · rintro z ⟨ha,hb,hc,he⟩
    refine ⟨⟨ha,hb,hc,he.trans_le (mul_le_mul_of_nonneg_right (sub_le_self t hΔ) ha.le)⟩,?_⟩
    exact fun h => (opening hr hd.1 hq hx z h).1 ⟨ha,hb,hc,he⟩
  · rintro z (⟨⟨ha,hb,hc,he⟩,_⟩|hz)
    · exact ⟨ha,hb,hc,he.trans_le (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hΔ) ha.le)⟩
    exact (opening hr hd.1 hq hx z hz).2
  exact disjoint_left.mpr fun _ hz hv => hz.1.not_gt hv.2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Band
end
