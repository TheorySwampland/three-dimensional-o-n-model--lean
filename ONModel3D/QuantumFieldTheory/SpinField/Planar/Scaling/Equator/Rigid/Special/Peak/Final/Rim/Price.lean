module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rim.Point
import Mathlib.Tactic.Positivity

/-! A covariance between two physical fields can be
bounded after expanding only one test at a time. The compact
test at the remote edge is kept outside the central sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Rim

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Equator.Quiet.Profile.Insertion (PositiveSource Pricing)
open Source.Representation
open Source.Lattice (siteAt)
variable {f g : Point 2 → ℝ} {x y : Point 2} {B C D K : ℝ} {n : ℕ}

variable {d e : Point 2 → ℝ}

theorem absolute {G : Point 2 → ℝ} (hd : Integrable d) (_hK : 0 ≤ K)
    (hg : ∀ x, d x ≠ 0 → |G x| ≤ K) :
    |∫ x, d x * G x| ≤ (∫ x, |d x|)*K := by
  rw [← Real.norm_eq_abs,← integral_mul_const]
  refine norm_integral_le_of_norm_le (hd.abs.mul_const K) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  by_cases hx : d x = 0
  · rw [hx,abs_zero,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hg x hx) (abs_nonneg _)

theorem Separated.field (p : Separated F B K) (hρ : 0 < F.ρ)
    (hk : 0 ≤ K) (hf : PositiveSource f B) (hc : Continuous f)
    (hd : Measurable d) (hi : Integrable d) (he : Integrable e)
    (hs : ∀ x, d x ≠ 0 → ∀ y, e y ≠ 0 → 2000000 ≤ ‖x-y‖) :
    |cov F f (F.field d) (F.field e)| ≤ (∫ y, |e y|)*((∫ x, |d x|)*K) := by
  have hw := Frame.covered_weight hρ hf.toCompactSource
  rw [(Density.covariance hρ he hw (field_bounded hρ hd hi)).value]
  refine absolute he (mul_nonneg (integral_nonneg (fun _ => abs_nonneg _)) hk) ?_
  intro y hy
  rw [cov_comm,(Density.covariance hρ hi hw (point_bounded hρ y)).value]
  refine absolute hi hk ?_
  intro x hx
  rw [cov_comm]
  exact p f hc hf x y (hs x hx y hy)

end Rim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
