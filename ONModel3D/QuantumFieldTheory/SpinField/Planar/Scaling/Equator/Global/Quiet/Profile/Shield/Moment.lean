module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Shell.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! First and second moments of a reading centered in a different
volume. The comparison of means only needs a first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open MeasureTheory hiding average
open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed.Gap.Pressure
open Twist (average marginal)

variable {Ω : Finset Site} {W A F G : Reading ↥Ω} {S : Finset ↥Ω} {k : ℝ}

def moment (W F : Reading ↥Ω) : ℝ := average W (fun z => |F z|)

theorem one (hW : Ferro W) : average W 1 = 1 := by
  have h : (∫ z, W z ∂XY.product ↥Ω) ≠ 0 := hW.mass_pos.ne'
  simp [average,h]

theorem moment_one (hW : Ferro W) : moment W 1 = 1 := by
  rw [moment,show (fun z => |(1 : Reading ↥Ω) z|) = 1 from funext (fun _ => abs_one),one hW]

theorem abs_average (hW : Ferro W) (F : Reading ↥Ω) : |average W F| ≤ moment W F := by
  rw [moment,average,average,abs_div,abs_of_pos (Twist.total_pos hW.continuous hW.pos)]
  refine div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans_eq ?_) hW.mass_pos.le
  exact integral_congr_ae (.of_forall fun z => by simp only [abs_mul,abs_of_pos (hW.pos z)])

theorem moment_nonneg (hW : Ferro W) (F : Reading ↥Ω) : 0 ≤ moment W F :=
  (abs_nonneg _).trans (abs_average hW F)

theorem moment_sq (hW : Ferro W) (hF : Continuous F) :
    moment W F ^ 2 ≤ average W (F*F) := by
  have h := Sphere.Barrier.Shell.cauchy (G := 1) hW hF.abs continuous_const
  have he : (fun z => |F z|) * (fun z => |F z|) = F*F := by
    funext z
    simp only [Pi.mul_apply,← sq,sq_abs]
  rw [mul_one,mul_one,one hW,mul_one,he] at h
  exact h

theorem moment_le (hW : Ferro W) (hA : Ferro A)
    (hd : ∀ z, marginal S W z ≤ k * marginal S A z)
    (hF : Continuous F) (hf : Supported S F) :
    moment W F ≤ k * moment A F := by
  have hs : Supported S (fun z => |F z|) := fun z y he => congrArg abs (hf _ _ he)
  rw [moment,moment,← Twist.integral_marginal hW.continuous hF.abs hs,
    ← Twist.integral_marginal hA.continuous hF.abs hs,← integral_const_mul]
  have hi {X : Reading ↥Ω} (hx : Continuous X) : Integrable X (XY.product ↥Ω) :=
    hx.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine integral_mono (hi (hF.abs.fun_mul (Twist.continuous_marginal S hW.continuous)))
    ((hi (hF.abs.fun_mul (Twist.continuous_marginal S hA.continuous))).const_mul _) ?_
  intro z
  exact (mul_le_mul_of_nonneg_left (hd z) (abs_nonneg (F z))).trans_eq (mul_left_comm ..)

private theorem affine (hA : Ferro A) (hF : Continuous F) (hG : Continuous G)
    {c b : ℝ} (h : ∀ z, F z ≤ c * G z + b) :
    average A F ≤ c * average A G + b := by
  have hi {X : Reading ↥Ω} (hx : Continuous X) : Integrable X (XY.product ↥Ω) :=
    hx.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg := hi (hG.fun_mul hA.continuous)
  have ha := hi hA.continuous
  rw [average,average,div_le_iff₀ (Twist.total_pos hA.continuous hA.pos),add_mul,← mul_div_assoc,
    div_mul_cancel₀ _ (Twist.total_pos hA.continuous hA.pos).ne',
    ← integral_const_mul,← integral_const_mul,← integral_add (hg.const_mul c) (ha.const_mul b)]
  exact integral_mono (hi (hF.fun_mul hA.continuous)) ((hg.const_mul c).add (ha.const_mul b))
    fun z => (mul_le_mul_of_nonneg_right (h z) (hA.pos z).le).trans_eq
      (by simp only [add_mul,mul_assoc])

theorem center_moment (hA : Ferro A) (hF : Continuous F)
    (hm : |average W F| ≤ k * moment A F) :
    moment A (center W F) ≤ (1+k) * moment A F := by
  rw [add_mul]
  exact affine hA (continuous_center W hF).abs hF.abs fun z =>
    (abs_sub _ _).trans (by rw [one_mul]; exact add_le_add_right hm _)

theorem center_square (hA : Ferro A) (hF : Continuous F)
    (hm : |average W F| ≤ k * moment A F) :
    average A (center W F * center W F) ≤ 2 * (1+k^2) * average A (F*F) := by
  have hp := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs,mul_pow] at hp
  have hu := hp.trans (mul_le_mul_of_nonneg_left (moment_sq hA hF) (sq_nonneg k))
  have hc := continuous_center W hF
  refine (affine hA (hc.mul hc) (hF.mul hF) (c := 2) (b := 2 * average W F ^ 2) ?_).trans ?_
  · intro z
    simp only [Pi.mul_apply,center]
    nlinarith only [sq_nonneg (F z + average W F)]
  linarith only [hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
end
