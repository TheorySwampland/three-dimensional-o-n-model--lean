module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Inverse
import Mathlib.Tactic.Linarith

/-! Shifted latitude radii induce curvature measures dominated by Lebesgue measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Integral

open Real Set Filter MeasureTheory
open Tip (angleOf bend)
open Strong.Hinge (Paid Priced Average zone)
open Latitude (widths)
open scoped Topology NNReal ENNReal

variable {r u v l w L t X A B C h δ : ℝ} {e : Bool}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x : H}

def reading (u r : ℝ) := bend (r+u)

theorem shifted (hr : r ∈ widths) (hu : |u| ≤ 1/100) :
    r+u ∈ Ioo (48/100:ℝ) (53/100) := by
  constructor <;> linarith only [hr.1,hr.2,abs_le.mp hu]

theorem curvature (hr : r ∈ widths) (hu : |u| ≤ 1/100) (e : Bool) :
    |sign e (reading u r)| ∈ Icc (1/2:ℝ) 10 := by
  have h := shifted hr hu
  have hp : 0 ≤ r+u := by linarith only [h.1]
  have h₁ : 2/5 ≤ sin (r+u) := by
    linarith only [h.1,pow_le_pow_left₀ hp h.2.le 3,sin_ge_sub_cube hp]
  have h₂ : 4/5 ≤ cos (r+u) := by
    linarith only [one_sub_sq_div_two_le_cos (x := r+u),pow_le_pow_left₀ hp h.2.le 2]
  have ht : |sign e (reading u r)| = |reading u r| := by cases e <;> simp [sign]
  have hs : 0 < sin (r+u) := by linarith only [h₁]
  rw [ht,reading,bend,abs_div,abs_neg,abs_of_pos hs,
    abs_of_pos (by linarith only [h₂] : 0 < cos (r+u)),mem_Icc,le_div_iff₀ hs,div_le_iff₀ hs]
  constructor <;> linarith only [sin_le_one (r+u),cos_le_one (r+u),h₁,h₂]

theorem meas (u : ℝ) : Measurable (reading u) :=
  (Real.continuous_cos.measurable.neg.div Real.continuous_sin.measurable).comp
    (measurable_id.add measurable_const)

theorem measure (hu : |u| ≤ 1/100) : Measure.map (reading u) (volume.restrict widths) ≤ volume := by
  let f : ℝ → ℝ := fun a => angleOf a-u
  have hl : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [f,Real.dist_eq,NNReal.coe_one,one_mul,sub_sub_sub_cancel_right] using Tip.angle_lip a b
  have hi : widths ⊆ f '' univ := by
    intro s hs
    have ht := shifted hs hu
    exact ⟨bend (s+u),trivial,by
      dsimp [f]
      rw [Tip.angle_bend (show s+u ∈ Ioo 0 π from
        ⟨by linarith only [ht.1],by linarith only [ht.2,pi_gt_three]⟩),add_sub_cancel_right]⟩
  have hc := Tip.length_cover MeasurableSet.univ hl.lipschitzOnWith hi
  rw [ENNReal.coe_one,one_smul,Measure.restrict_univ] at hc
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply (meas u) hs]
  refine (hc _).trans ?_
  rw [Measure.map_apply hl.continuous.measurable ((meas u) hs)]
  exact measure_mono fun x hx => by
    change reading u (f x) ∈ s at hx
    simpa only [reading,f,sub_add_cancel,Tip.bend_angle] using hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Integral
end
