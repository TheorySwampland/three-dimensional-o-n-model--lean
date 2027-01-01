module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Speed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! Upgrade simultaneous weak derivatives against all magnetic words
to a strong derivative by integrating a continuous vector field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift

open Critical Filter Metric MeasureTheory
open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT (axis)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Regular Deep raised lowered raised_lift lowered_lift
  move_K_one transverse_bound Word vector inner_vector_ext)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {r a R : Spacing}
    (s : Radial.System Q Δ) (j : Vertex.Joint Q)
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)

theorem larger (hr : Regular r.val) :
    ∃ a : Spacing, r.val < a.val ∧ Regular a.val := by
  obtain ⟨x,y,hx,hy,hyx,he⟩ := hr.factor
  obtain ⟨z,hyz,hzx⟩ := exists_between hyx
  have hz : Deep z := by
    have hp := hy.1.1.trans hyz
    exact ⟨⟨hp,hzx.le.trans hx.1.2⟩,mul_pos (Real.exp_pos _) hp,
      (mul_le_mul_of_nonneg_left hzx.le (Real.exp_pos _).le).trans hx.2.2⟩
  refine ⟨⟨x*z,mul_pos hx.1.1 hz.1.1⟩,?_,hx.1.mul hz.1,x,z,hx,hz,hzx,rfl⟩
  exact he.symm.trans_lt (mul_lt_mul_of_pos_left hyz hx.1.1)

theorem strong {f g : ℝ → space Q Δ} (hg : Continuous g)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ w : Word,
      HasDerivAt (fun u => ⟪vector K₁ Δ w,f u⟫) ⟪vector K₁ Δ w,g t⟫ t) :
    ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (g t) t := by
  let p (t : ℝ) := ∫ u in (0:ℝ)..t, g u
  have hp (t) : HasDerivAt p (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff_ball.mp h
  have he (t) (ht : t ∈ ball (0:ℝ) ε) : f t = p t + (f 0 - p 0) := by
    rw [add_comm,← sub_eq_iff_eq_add]
    apply inner_vector_ext
    intro w
    let a := vector K₁ Δ w
    let F (u : ℝ) := ⟪a,f u-p u⟫
    have hd (u : ℝ) (hu : u ∈ ball (0:ℝ) ε) : HasDerivAt F 0 u := by
      have hh := (hasDerivAt_const u a).inner ℝ (hp u)
      rw [inner_zero_left,add_zero] at hh
      have h₁ : HasDerivAt (fun v => ⟪a,f v⟫) ⟪a,g u⟫ u := hb u hu w
      simpa only [F,inner_sub_right,sub_self] using h₁.fun_sub hh
    change ⟪f t - p t,a⟫ = ⟪f 0 - p 0,a⟫
    rw [real_inner_comm,real_inner_comm a (f 0 - p 0)]
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) ε).isPreconnected
      (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd u hu).deriv) ht (mem_ball_self hε)
  filter_upwards [ball_mem_nhds (0:ℝ) hε] with t ht
  refine ((hp t).add_const (f 0 - p 0)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds ht] with u hu
  exact he u hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift
end
