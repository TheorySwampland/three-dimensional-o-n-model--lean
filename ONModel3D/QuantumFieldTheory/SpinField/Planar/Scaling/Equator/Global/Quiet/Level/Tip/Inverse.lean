module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Meridian
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Change
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two true curvatures at a moving contact recover the two
latitude parameters by a uniformly Lipschitz inverse. This compares
the unweighted test integral with the full curvature integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open Real Set Biarc MeasureTheory
open Loop (patch)
open scoped ENNReal NNReal

variable {e a : ℝ}

def angleOf (x : ℝ) := π/2 + arctan x

theorem bend_angle (x : ℝ) : bend (angleOf x) = x := by
  simp only [bend,angleOf,cos_add,sin_add,cos_pi_div_two,sin_pi_div_two,zero_mul,
    one_mul,zero_sub,neg_neg,add_zero,← tan_eq_sin_div_cos,tan_arctan]

theorem angle_bend (ha : a ∈ Ioo 0 π) : angleOf (bend a) = a := by
  have h : bend a = tan (a-π/2) := by
    rw [show a-π/2 = -(π/2-a) by ring,tan_neg,tan_eq_sin_div_cos,
      sin_pi_div_two_sub,cos_pi_div_two_sub,bend,neg_div]
  rw [angleOf,h,arctan_tan (by linarith only [ha.1]) (by linarith only [ha.2])]
  ring

theorem angle_lip (a b : ℝ) : |angleOf a - angleOf b| ≤ |a-b| := by
  have h : LipschitzWith 1 arctan := by
    apply lipschitzWith_of_nnNorm_deriv_le differentiable_arctan
    intro x
    rw [Real.deriv_arctan]
    change ‖1 / (1 + x^2)‖ ≤ (1:ℝ)
    rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg x]
  simpa only [angleOf,add_sub_add_left_eq_sub,Real.dist_eq,NNReal.coe_one,one_mul]
    using h.dist_le_mul a b

def inverse (e : ℝ) (p : ℝ × ℝ) := (angleOf (e*p.1) - e*angleOf p.2, angleOf p.2)

theorem bends_inverse (he : e^2 = 1) (p : ℝ × ℝ) :
    bends e (inverse e p).1 (inverse e p).2 = p := by
  simp only [bends,inverse,sub_add_cancel,bend_angle,← mul_assoc,← sq,he,one_mul]

theorem inverse_bends (he : e^2 = 1) {z : ℝ × ℝ} (hz : z ∈ patch) :
    inverse e (bends e z.1 z.2) = z := by
  have hr : z.2 ∈ Ioo 0 π := ⟨by linarith only [hz.2.1],by linarith only [hz.2.2,pi_gt_three]⟩
  have ht : z.1 + e*z.2 ∈ Ioo 0 π := by
    rcases sq_eq_one_iff.mp he with h|h <;> rw [h] <;> constructor <;>
      linarith only [hz.1.1,hz.1.2,hz.2.2,hz.2.1,pi_gt_three]
  simp only [inverse,bends,← mul_assoc,← sq,he,one_mul,angle_bend ht,angle_bend hr,
    add_sub_cancel_right]

theorem inverse_lip (he : e^2 = 1) : LipschitzWith 2 (inverse e) := by
  have hh : |e| = 1 := by rcases sq_eq_one_iff.mp he with h|h <;> simp [h]
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h₁ := angle_lip (e*p.1) (e*q.1)
  rw [← mul_sub,abs_mul,hh,one_mul] at h₁
  have h₂ := angle_lip p.2 q.2
  norm_num only [inverse,Prod.dist_eq,Real.dist_eq,show ((2:ℝ≥0):ℝ) = 2 by norm_num]
  have hx := le_max_left |p.1-q.1| |p.2-q.2|
  have hy := le_max_right |p.1-q.1| |p.2-q.2|
  refine max_le ?_ (by linarith only [h₂,hy,abs_nonneg (p.2-q.2)])
  rw [sub_sub_sub_comm,← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,hh,one_mul]
  linarith only [h₁,h₂,hx,hy]

theorem bends_integral (he : e^2 = 1) (F : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ z in patch, F (bends e z.1 z.2)) ≤ (2:ℝ≥0∞)^2 * ∫⁻ p in core, F p := by
  have hs : IsClosed core := (isClosed_le continuous_fst.abs continuous_const).inter
    ((isClosed_le continuous_snd.abs continuous_const).inter
      (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs))
  have hu := inverse_lip he
  have hi : patch ⊆ inverse e '' core := fun z hz =>
    ⟨_,bends_core he hz.1 hz.2,inverse_bends he hz⟩
  have hh := area_cover hs.measurableSet hu.lipschitzOnWith hi
  let f := fun z : ℝ × ℝ => F (bends e z.1 z.2)
  refine (lintegral_mono' hh (le_refl f)).trans ?_
  rw [lintegral_smul_measure,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (lintegral_map_le f
    (hu.continuous.measurable.aemeasurable)) bot_le).trans_eq ?_
  simp only [f,bends_inverse he,ENNReal.coe_ofNat]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end
