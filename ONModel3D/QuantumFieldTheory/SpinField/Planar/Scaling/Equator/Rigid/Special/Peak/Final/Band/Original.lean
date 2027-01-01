module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Denominator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The inverse radial center map is uniformly Lipschitz.
Each coordinate on the resulting chart can be used separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Band

theorem Chart.x_lipschitz (p : Chart) (y z : Point 2) :
    ‖p.x y-p.x z‖ ≤ 3*‖y-z‖ := by
  have h := moving_distance p.t p.pos.le p.path (p.x y) (p.x z)
  unfold Chart.x at *
  rw [moving_original p.t p.pos.le p.path,moving_original p.t p.pos.le p.path] at h
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le p.tread
    (one_le_J p.pos.le p.path _))).trans h

theorem Chart.x_bound (p : Chart) (y : Point 2) : ‖p.x y‖ ≤ ‖y‖ := by
  have he : moving p.t p.s (p.x y) p.u = y := moving_original p.t p.pos.le p.path y
  conv_rhs => rw [← he,moving,norm_smul,norm_neg]
  have hp := one_le_mul_of_one_le_of_one_le p.tread (one_le_J p.pos.le p.path (p.x y))
  rw [Real.norm_of_nonneg (zero_le_one.trans hp)]
  exact le_mul_of_one_le_left (norm_nonneg _) hp

theorem Chart.continuous_x (p : Chart) : Continuous p.x := by
  refine LipschitzWith.continuous (K := 3) (LipschitzWith.of_dist_le_mul fun y z => ?_)
  simpa only [dist_eq_norm,NNReal.coe_ofNat] using p.x_lipschitz y z

theorem original : Regular Chart.x := by
  have hp := (Moderate.constant (show (0:ℝ) ≤ 12 by norm_num)).mul
    (Moderate.variable_price.pow 2)
  refine ⟨_,hp,fun p => ⟨fun y hy => (p.x_bound y).trans hy,fun y _ z _ =>
    (p.x_lipschitz y z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩⟩
  linarith only [one_le_pow₀ (n := 2) p.one]

theorem Regular.coordinate {f : Chart → Point 2 → Point 2} (h : Regular f)
    (i : Fin 3) : Regular (fun p y => f p y i) := by
  obtain ⟨P,hp,he⟩ := h
  exact ⟨P,hp,fun p => ⟨fun y hy => (norm_le_pi_norm _ i).trans ((he p).1 _ hy),
    fun y hy z hz => (norm_le_pi_norm (f p y-f p z) i).trans ((he p).2 _ hy _ hz)⟩⟩

theorem quadratic : Regular (fun p y => Source.quadratic (p.x y)) := by
  have he (p : Chart) (y : Point 2) : Source.quadratic (p.x y) =
      (p.x y 0 * p.x y 0 + p.x y 1 * p.x y 1 + p.x y 2 * p.x y 2) * (4:ℝ)⁻¹ := by
    rw [quadratic_dot,div_eq_mul_inv]
    exact congrArg (· * (4:ℝ)⁻¹) (Fin.sum_univ_three (fun i : Fin 3 => p.x y i * p.x y i))
  simp only [he]
  exact (((original.coordinate 0).mul (original.coordinate 0) |>.add
    ((original.coordinate 1).mul (original.coordinate 1))).add
    ((original.coordinate 2).mul (original.coordinate 2))).mul (Regular.const _)


end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
