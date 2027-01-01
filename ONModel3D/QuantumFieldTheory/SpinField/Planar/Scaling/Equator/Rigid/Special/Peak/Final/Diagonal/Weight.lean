module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Definition
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single integrable weight for both ends of the
translated sensor integral. The exponent near zero can be
chosen after fixing the physical aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r v ε H A E J K h : ℝ}

def localPart (τ : ℝ) := (ball (0:Point 2) 2).indicator
  (fun y => ‖y‖^(-(3-τ)))

def tail (δ : ℝ) (y : Point 2) := (1+‖y‖)^(-(3+δ))

def weight (τ δ : ℝ) (y : Point 2) := localPart τ y + tail δ y

theorem local_nonneg (τ : ℝ) (y : Point 2) : 0 ≤ localPart τ y :=
  indicator_nonneg (fun _ _ => by positivity) _

theorem tail_le (τ δ : ℝ) (y : Point 2) : tail δ y ≤ weight τ δ y :=
  le_add_of_nonneg_left (local_nonneg ..)

theorem positive (τ δ : ℝ) (y : Point 2) : 0 < weight τ δ y :=
  lt_of_lt_of_le (by unfold tail; positivity : 0 < tail δ y) (tail_le ..)

theorem integrable (ht : 0 < τ) (hd : 0 < δ) : Integrable (weight τ δ) := by
  have hf : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  have ha : Integrable (tail δ) :=
    integrable_one_add_norm (by rw [hf]; push_cast; linarith)
  have hb : Integrable (localPart τ) := by
    refine (integrable_indicator_iff measurableSet_ball).mpr ?_
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 3-τ)
      (by rw [hf]; norm_num) (by rw [hf]; push_cast; linarith only [ht])
      (.of_forall fun x => ?_) (Measurable.aestronglyMeasurable (by fun_prop))
    rw [Real.norm_of_nonneg (by positivity),one_mul]
  exact hb.add ha

theorem inside (h : ‖y‖ ≤ 1) :
    ‖y‖^(-(3-τ)) ≤ weight τ δ y := by
  have hi : y ∈ ball (0:Point 2) 2 := by rw [mem_ball,dist_zero_right]; linarith
  rw [weight,localPart,indicator_of_mem hi]
  exact le_add_of_nonneg_right (by unfold tail; positivity)

theorem outside (hd : δ ≤ 1) (h : ‖y‖ ≤ E) (he : 1 ≤ E) :
    1 ≤ (2*E)^4 * weight τ δ y := by
  have hp : 0 < 1 + ‖y‖ := by positivity
  have ha : (1+‖y‖)^(3+δ) ≤ (2*E)^4 := by
    refine (rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg y))
      (show 3+δ ≤ (4:ℝ) by linarith)).trans ?_
    norm_cast
    exact pow_le_pow_left₀ hp.le (by linarith) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail_le τ δ y) (by positivity :
    0 ≤ (2*E)^4))
  rw [tail,rpow_neg hp.le,← div_eq_mul_inv,one_le_div (by positivity)]
  exact ha

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
