module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fundamental
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Angle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Two components of the derivative of the time average. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Filter MeasureTheory Real Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open scoped Topology

structure Rates (H : ℝ × ℝ → ℝ) (t x dt dx : ℝ) : Prop where
  diff : DifferentiableAt ℝ H (t,x)
  speed : fderiv ℝ H (t,x) (1,0) = dt
  angle : fderiv ℝ H (t,x) (0,1) = dx

variable {α t x r dt dx c e : ℝ} {H F A : ℝ × ℝ → ℝ}

theorem Rates.direction (h : Rates H t x dt dx) (hd : 0 ≤ dx) (hl : -e ≤ dt - c * dx) :
    Window.Direction H c e t x :=
  ⟨h.diff, hd.trans h.angle.ge, by rw [h.speed,h.angle]; exact hl⟩

theorem rates {g G : ℝ → ℝ} (hα : 0 < α) (hr : 0 < r)
    (hf : ∀ z ∈ Metric.ball x r, Measurable fun u => F (u,z))
    (ha : Measurable fun u => A (u,x))
    (hi : Weighted α (fun u => F (u,x)) 0)
    (hg : Weighted α g 0) (hm : Measurable g)
    (hd : ∀ u z, z ∈ Metric.ball x r → HasDerivAt (fun y => F (u,y)) (A (u,z)) z)
    (hb : ∀ u z, z ∈ Metric.ball x r → ‖A (u,z)‖ ≤ g u)
    (hG : Measurable G) (hW : Weighted α G 0)
    (hv : ∀ a b, F (b,x) - F (a,x) = ∫ v in a..b, G v) (t : ℝ) :
    Rates (average α F) t x (smooth α G t) (smooth α (fun u => A (u,x)) t) := by
  have hf' := hf _ (Metric.mem_ball_self hr)
  have hu := integrable_density (F := fun p => g p.1) (w := (t,x)) (hg.all hα hm t)
  obtain ⟨hd',he⟩ := differentiated (w := (t,x)) (F := F) (A := A) (g := g)
    hα hr hf ha (hi.all hα hf' t) hu hd hb
  refine ⟨he.differentiableAt, ?_, ?_⟩
  · have hx : HasDerivAt (average α F ∘ fun u => (u,x))
        (fderiv ℝ (average α F) (t,x) (1,0)) t :=
      he.differentiableAt.hasFDerivAt.comp_hasDerivAt (l := average α F) (f := fun u => (u,x)) t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    exact hx.unique (smooth_primitive hα hf' hG hi hW hv t)
  · change _ = average α A (t,x)
    rw [he.fderiv, ContinuousLinearMap.integral_apply hd', average_eq]
    apply integral_congr_ae
    filter_upwards with u
    simp [differential, density]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
