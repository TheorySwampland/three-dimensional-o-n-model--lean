module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Optics.Difference
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A logarithmic direction with a bounded Lipschitz norm
gives a signed source increment with no loss of spatial mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_smooth cut_compact PositiveSource)
open Equator.Quiet.Profile (gain gain_pos codim)
open Source.Lattice (Window Units chartDecay chartDecay_pos scalePrice)
open Source.Motion (D D_pos Q Q_nonneg)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Optics

variable {F : Frame} {w : Window} {m t t' s E B C R : ℝ} {c d x y : Point 2}

theorem root_gain (hy : ‖y‖ ≤ 1) : ‖y‖ ≤ √‖y‖ := by
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (norm_nonneg _),sq]
  exact mul_le_of_le_one_right (norm_nonneg _) hy

def slopeCost (B E : ℝ) :=
  B*variation B E + (B*(2*E))*variation B E + B*variation B E

theorem slope_ge (hb : 1 ≤ B) (he : 1 ≤ E) : B*variation B E ≤ slopeCost B E := by
  have hh := price_pos hb he
  have h₁ := zero_lt_one.trans_le hb
  have h₂ := zero_lt_one.trans_le he
  unfold slopeCost
  exact le_add_of_nonneg_left (by positivity)

theorem At.envelope (h : At E s t c) (hb : Constants F.ν B) (w : Window) (d y : Point 2) :
    |source F w t s c d y| ≤ variation B E * Source.Decay.density y :=
  (h.decay hb w d y).trans (mul_le_mul (variation_ge hb.price.1 h.one)
    (Source.Lattice.chartDecay_le _) (chartDecay_pos _).le (price_pos hb.price.1 h.one).le)

theorem At.value (h : At E s t c) (hb : Constants F.ν B) (w : Window) (d y : Point 2) :
    |source F w t s c d y| ≤ variation B E :=
  (h.envelope hb w d y).trans (mul_le_of_le_one_right (price_pos hb.price.1 h.one).le
    (Source.Decay.unit _))

theorem At.slope (h : At E s t c) (hb : Constants F.ν B) (hw : 1 ≤ w.f) (d : Point 2)
    {J : ℝ} {g : Point 2 → ℝ} (hj : 1 ≤ J) (hg : Single.Test J g) :
    Size (Source.Insertion.driveTest F (source F w t s c d) (Single.length t s c) g) (slopeCost B E * J) := by
  let a (y : Point 2) := -codim F.ν (F.t+Single.length t s c y)
  let f := source F w t s c d
  have ha (y) : |a y| ≤ B := (abs_neg _).trans_le (hb.slope _)
  have hB := zero_lt_one.trans_le hb.price.1
  have hJ := zero_lt_one.trans_le hj
  have hv := price_pos hb.price.1 h.one
  have hu := slope_ge hb.price.1 h.one
  have hp := (mul_pos hB hv).trans_le hu
  have hc : Continuous a :=
    ((Source.Insertion.continuous_codim hb.free).comp (continuous_const.add h.length_continuous)).neg
  have hk : HasCompactSupport f := field_compact F (zero_lt_one.trans_le hw) t s c d
  refine ⟨(hc.mul (h.field_continuous hb.free w d)).mul hg.1,
    (hk.mul_left (f := a)).mul_right,by positivity,?_,?_⟩
  · intro y
    change |a y*f y*g y| ≤ _
    rw [abs_mul,abs_mul]
    refine (mul_le_mul (mul_le_mul (ha y) (h.envelope hb w d y) (abs_nonneg _) hB.le)
      (hg.2.1 y) (abs_nonneg _) (by have := Source.Decay.positive y; positivity)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu
      (Source.Decay.positive y).le) hJ.le).trans_eq (by ring)
  intro y hy
  have hd : |a y-a 0| ≤ B*(2*E)*‖y‖ := by
    unfold a
    rw [neg_sub_neg,abs_sub_comm]
    refine (hb.change ..).trans ?_
    rw [add_sub_add_left_eq_sub,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using h.length_spatial y 0) hB.le
  have hi := product (ha y) (h.value hb w d 0) (by simpa using h.spatial hb hw d y 0 :
    |f y - f 0| ≤ variation B E * ‖y‖) hd
  have h₀ : |a y*f y| ≤ B*variation B E := by
    rw [abs_mul]
    exact mul_le_mul (ha _) (h.value hb w d _) (abs_nonneg _) hB.le
  have hg' : |g y-g 0| ≤ J*‖y‖ := by simpa using hg.2.2 y 0
  exact (product h₀ (hg.2.1 0) hg' hi).trans
    ((by unfold slopeCost; ring : _ = slopeCost B E * J * ‖y‖).le.trans
      (mul_le_mul_of_nonneg_left (root_gain hy) (mul_pos hp hJ).le))

end Optics

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
