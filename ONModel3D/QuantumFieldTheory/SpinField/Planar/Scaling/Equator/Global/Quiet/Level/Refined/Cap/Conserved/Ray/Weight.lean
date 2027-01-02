module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Semigroup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Plane
import Mathlib.Tactic.Ring

/-! Scaling and rotation of a smooth one-point reading determine the weights of all three complex first derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress.Geometry
open Stress.Insertion.Radial
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → ℂ} {x a b : E} {k : ℕ} {c : ℂ}

structure Weight (k m : ℕ) (f : Point 2 → ℂ) : Prop where
  smooth : ∀ {x}, radius x < 1 → ContDiffAt ℝ ∞ f x
  scale : ∀ {t}, UnitRadius t → ∀ {x}, radius x < 1 → f (t • x) = (t:ℂ)^k * f x
  turn : ∀ (t : ℝ) {x}, radius x < 1 → f (rotation t x) = (phase t)^m * f x

variable {m r : ℕ} {p u v : Point 2} {w : Point 2 → ℂ}

theorem shrink {t : ℝ} (ht : UnitRadius t) (hp : radius p < 1) : radius (t • p) < 1 := by
  rw [radius_smul ht.1.le]
  exact (mul_lt_of_lt_one_right ht.1 hp).trans_le ht.2

theorem step_eq {L : Point 2 →L[ℝ] Point 2} {d : ℂ}
    (hL : Change L u v u v c) (hw : ContDiffAt ℝ ∞ w p)
    (hw' : ContDiffAt ℝ ∞ w (L p)) (he : ∀ x, radius x < 1 → w (L x) = d * w x)
    (hp : radius p < 1) : c * step u v w (L p) = d * step u v w p := by
  have hh : (fun x => w (L x)) =ᶠ[𝓝 p] fun x => d * w x := by
    filter_upwards [continuous_radius.continuousAt.eventually_lt_const hp] with x hx
    exact he x hx
  have hs := hL.linear 1 hw'
  rw [pow_one] at hs
  exact hs.symm.trans (((congr_jet u v 1 hh).eq_of_nhds).trans (constant_mul u v 1 d hw))

theorem Weight.step_of (h : Weight (k+1) m w)
    (hR : ∀ t, ∃ c : ℂ, c ≠ 0 ∧ Change (rotation t) u v u v c ∧
      c * phase t ^ r = phase t ^ m) : Weight k r (step u v w) := by
  refine ⟨fun hp => smooth_step _ _ (h.smooth hp),?_,?_⟩
  · intro t ht x hx
    refine mul_left_cancel₀ (show (t:ℂ) ≠ 0 by exact_mod_cast ht.1.ne') ?_
    have he := step_eq (scale_change u v t) (h.smooth hx) (h.smooth (shrink ht hx))
      (fun _ hy => h.scale ht hy) hx
    rw [pow_succ',mul_assoc] at he
    exact he
  intro t x hx
  obtain ⟨c,hc,hL,he⟩ := hR t
  refine mul_left_cancel₀ hc ?_
  rw [step_eq hL (h.smooth hx) (h.smooth (by rwa [rotation_radius]))
    (fun _ hy => h.turn t hy) hx,← mul_assoc,he]

theorem Weight.up (h : Weight (k+1) m w) :
    Weight k (m+1) (step (axis 0) (axis 1) w) := by
  refine h.step_of fun t => ⟨_,phase_ne (-t),rotate_up t,?_⟩
  rw [pow_succ',← mul_assoc,mul_comm (phase (-t)),phase_cancel,one_mul]

theorem Weight.down (h : Weight (k+1) (m+1) w) :
    Weight k m (step (axis 0) (-axis 1) w) :=
  h.step_of fun t => ⟨_,phase_ne t,rotate_down t,(pow_succ' _ _).symm⟩

theorem Weight.perp (h : Weight (k+1) m w) :
    Weight k m (step (axis 2) 0 w) :=
  h.step_of fun t => ⟨1,one_ne_zero,rotate_axis t,one_mul _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
