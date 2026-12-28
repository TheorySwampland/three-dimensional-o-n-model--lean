module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Window

/-! Pointwise magnetic and double readings with both ordinary legs
outside the half-radius. Only the dyadic charge history enters the
second comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open NonGaussian NearLeg
open Scaling.Collision.Fusion (A B)
open Scaling.Collision.Fusion.Estimate (H)
open Critical (slidingConstant slidingConstant_pos)
open Scaling.Thermal.Length.Ratio

variable {β : Band} {s t M : ℕ}

theorem density_smaller (β : Band) (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ M*s) :
    A (XY.freeState β) s ≤ (M:ℝ)^3 * A (XY.freeState β) t := by
  have hp := hs.trans_le hst
  have hh := Return.Active.band β
  have hm : boxSum (XY.freeState β) s ≤ boxSum (XY.freeState β) t :=
    Critical.susceptibility_mono hh.regular.nonneg hst
  have he : (t:ℝ)^3 ≤ (M:ℝ)^3 * (s:ℝ)^3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast ht) 3
  have hx : 0 ≤ boxSum (XY.freeState β) t := (Scaling.Record.Axis.regular_positive hh.regular t).le
  rw [A, A, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul hm he (by positivity) hx).trans_eq (by ring)

theorem far_ordinary (β : Band) (hs : 0 < s) {x u : Site}
    (hu : (s:ℝ) / 2 ≤ dist x u) :
    spinTwoPoint (XY.freeState β) (x-u) ≤ factor * A (XY.freeState β) s := by
  refine Ratio.Window.point_near (Return.Active.band β) hs ?_
  rw [← dist_eq_norm]
  linarith only [hu,dist_nonneg (x := x) (y := u)]

theorem far_double {F : ℝ} (hF : 1 ≤ F) :
    ∃ K > (0:ℝ), ∀ (β : Band) (j : ℕ), 1 ≤ j →
      let ν := XY.freeState (β:ℝ)
      let s := (2:ℕ)^j
      Charge.Regular (B ν) (-Mark.slope) F s → ∀ x u v : Site,
      (s:ℝ)/2 ≤ dist x u → (s:ℝ)/2 ≤ dist x v → H ν x u v ≤ K * A ν s * B ν s := by
  obtain ⟨Z,hZ,hz⟩ := Ratio.Window.uniform Mark.slope_pos.le Mark.slope_lt
  have hz' := zero_lt_one.trans_le hZ
  have hf := zero_lt_one.trans_le hF
  have hS := slidingConstant_pos
  refine ⟨Z * slidingConstant * 8 * ((2:ℝ)^Mark.slope * F),by positivity,?_⟩
  intro β j hj ν s hr x u v hu hv
  have ht : 2^(j-1) ≤ s := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have he : s = 2 * 2^(j-1) := by
    unfold s
    rw [← pow_succ', Nat.sub_add_cancel hj]
  have hh : (s:ℝ)/2 = (↑(2^(j-1):ℕ):ℝ) := by
    rw [he, Nat.cast_mul, Nat.cast_two, mul_div_cancel_left₀ _ two_ne_zero]
  rw [hh] at hu hv
  have hn := Return.Active.band β
  have ha : A ν (2^(j-1)) ≤ 8 * A ν s := by
    simpa only [Nat.cast_two, show (2:ℝ)^3 = 8 by norm_num] using
      density_smaller β (by positivity) ht he.le
  have hw : width ν Mark.slope (j-1) ≤ ((2:ℝ)^Mark.slope * F) * B ν s := by
    have he' : (2:ℝ)^j / 2^(j-1) = 2 := by
      rw [div_eq_iff (by positivity), ← pow_succ', Nat.sub_add_cancel hj]
    have hl := Long.Range.dyadicWeight_scale (B ν) Mark.slope (Nat.sub_le j 1)
    rw [he'] at hl
    exact hl.trans ((mul_le_mul_of_nonneg_left (Mark.width_same hr)
      (show 0 ≤ (2:ℝ)^Mark.slope by positivity)).trans_eq (mul_assoc ..).symm)
  have hp := Mark.one_leg hn hZ (hz β) le_rfl hu hv
  exact hp.trans ((mul_le_mul (mul_le_mul_of_nonneg_left ha (mul_pos hz' hS).le) hw
    (hn.width_pos _ _).le (mul_nonneg (mul_pos hz' hS).le
      ((hn.A_pos (by positivity)).le.trans ha))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
