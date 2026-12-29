module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Turn.Geometry

/-! Both the original and the reflected tests converge on the sphere.
The deleted pole has zero volume and no residual covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Filter MeasureTheory Set Real
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

variable {a x : Point 2} {Δ : ℝ} {p q : Point 2 → ℝ}

def Carries (Δ : ℝ) (a : Point 2) (p q : Point 2 → ℝ) : Prop :=
  ∀ x : Point 2, x ≠ a → factor a x ^ (Δ-3) * p x = q (turn a x)

theorem carries_weight (Δ : ℝ) (a : Point 2) :
    Carries Δ a (weight (3-Δ)) (weight (3-Δ)) := by
  intro x hx
  rw [← weight_turn (3-Δ) hx,mul_left_comm,← Real.rpow_add (factor_pos hx),
    sub_add_sub_cancel,sub_self,Real.rpow_zero,mul_one]

theorem turned_below {f : RealTest} (hf : HasCompactSupport ⇑f) (ha : a ∉ tsupport ⇑f)
    (hb : Below Δ ⇑f) : Below Δ ⇑(turned Δ a f) := by
  refine ⟨(turned Δ a f).continuous.measurable,fun x => ?_⟩
  by_cases hx : x = a
  · rw [hx,turned_at Δ hf ha]
    exact ⟨le_rfl,(weight_pos _ _).le⟩
  have he := turned_apply Δ hf ha (turn_ne hx)
  have hk := carries_weight Δ a _ (turn_ne hx)
  rw [turn_twice] at he hk
  have hh := (Real.rpow_pos_of_pos (factor_pos (turn_ne hx)) (Δ-3)).le
  rw [he]
  exact ⟨mul_nonneg hh (hb.range _).1,
    (mul_le_mul_of_nonneg_left (hb.range _).2 hh).trans_eq hk⟩

theorem Carries.approaches (hc : Carries Δ a p q)
    (hp : ContDiff ℝ ∞ p) (hb : Below Δ p) :
    Approaches Δ q (fun n => turned Δ a (punctured hp a n)) := by
  refine ⟨fun n => turned_below (f := punctured hp a n) (trim_compact p a n)
    (trim_off p a n) ((Probe.approaches hp hb a).bounded n),?_⟩
  have h : ∀ᵐ x : Point 2, x ≠ a := by simp [ae_iff]
  filter_upwards [h] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [trim_eventual p (turn_ne hx)] with n hn
  have he := turned_apply Δ (f := punctured hp a n)
    (trim_compact p a n) (trim_off p a n) (turn_ne hx)
  have hk := hc _ (turn_ne hx)
  rw [turn_twice] at he hk
  rw [he,show punctured hp a n (turn a x) = p (turn a x) from hn,hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end
