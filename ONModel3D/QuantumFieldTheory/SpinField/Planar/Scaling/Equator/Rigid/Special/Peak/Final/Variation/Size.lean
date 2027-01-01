module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Tame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Source
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rescaled tangent is smaller than the background pointwise and fits
the unit-patch partition estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile (codim)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)
open Source.Expansion (affine Series raw Segment)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {A B C R H K r M : ℝ}
    {F : Frame} {f g u ω b : Point 2 → ℝ} {P : Pricing F.ν B}
    {J : (Point 2 → ℝ) → ℝ → ℝ}

open Equator.Quiet.Profile.Transport
variable {a : Velocity}
open Equator.Quiet.Profile.Price (Hole)
open Source.Lattice (Window)
open Source.Expansion (Posted Mark Family)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {X : ℝ} {w : Window} {q : Hole} {z : Site}
open Source.Insertion (driveTest)

variable {D E m L B₀ : ℝ} {W : Point 2 → ℝ}

def tangent (F : Frame) (W ω g : Point 2 → ℝ) (D : ℝ) :=
  driveTest F (F.source W ω) ω (shrink D g)

def small (D : ℝ) := 2*(2*D^2*D)*D⁻¹^9

theorem tiny (hD : 2000 ≤ D) : small D ≤ D ∧ 729 * D^3 * small D ≤ 1 := by
  have hd : 0 < D := by linarith
  have hh : 2916 ≤ D^3 := by
    exact (show (2916:ℝ) ≤ 2000^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hD 3)
  have hi : 729 * D^3 * small D ≤ 1 := by
    unfold small
    field_simp
    linarith only [hh]
  refine ⟨?_,hi⟩
  have he : 1 ≤ 729*D^3 := by linarith only [hh]
  exact ((le_mul_of_one_le_left (by unfold small; positivity) he).trans hi).trans
    (by linarith only [hD])

namespace Data

variable (h : Data F B D E m W ω g)
include h

theorem base (hB : B ≤ D) : Stem D D (F.source W ω) := by
  refine ⟨h.regular.smooth,fun x hx => h.regular.support x hx.le,fun x => ?_,h.regular.slope⟩
  rw [abs_of_nonneg (h.regular.range x).1]
  exact (h.regular.range x).2.trans hB

theorem narrow (hD : 2000 ≤ D) : Tame (D⁻¹^9) (shrink D g) :=
  Tame.shrink ⟨h.bound,h.slope⟩ (by linarith only [hD])

theorem norm (hD : 2000 ≤ D) (x : Point 2) : |shrink D g x| ≤ 1 := by
  refine ((h.narrow hD).bound x).trans ?_
  have hp : 1 ≤ D := by linarith only [hD]
  exact pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hp)) (inv_le_one_of_one_le₀ hp)

theorem relative (ha : Uniform F.ν (n+1) A) (hA : A ≤ D) (hD : 2000 ≤ D) (x : Point 2) :
    |tangent F W ω g D x| ≤ F.source W ω x := by
  have hd : 1 ≤ D := by linarith only [hD]
  have hp := zero_lt_one.trans_le hd
  have hi : D*(D⁻¹^9) ≤ 1 := by
    rw [inv_pow,← div_eq_mul_inv,div_le_one (by positivity)]
    simpa using pow_le_pow_right₀ hd (by norm_num : 1 ≤ (9:ℕ))
  simp only [tangent,driveTest,Source.Insertion.drive,Pi.mul_apply,abs_mul,abs_neg,
    abs_of_nonneg (h.regular.range x).1]
  rw [mul_right_comm]
  exact mul_le_of_le_one_left (h.regular.range x).1
    ((mul_le_mul ((ha.value _).trans hA) ((h.narrow hD).bound x)
      (abs_nonneg _) hp.le).trans hi)

theorem tangent_bound (hν : IsFreeBoundaryState betaChi F.ν) (ha : Uniform F.ν (n+1) A)
    (hA : A ≤ D) (hB : B ≤ D) (hD : 2000 ≤ D) :
    Tame (small D) (tangent F W ω g D) :=
  ((h.tame hν ha hA).mul ⟨(h.base hB).bound,h.regular.slope⟩).mul (h.narrow hD)

theorem direction_smooth : ContDiff ℝ 1 (shrink D g) := contDiff_const.smul h.direction

theorem stem (hν : IsFreeBoundaryState betaChi F.ν) (ha : Uniform F.ν (n+1) A)
    (hA : A ≤ D) (hB : B ≤ D) (hD : 2000 ≤ D) :
    Stem D D (tangent F W ω g D) := by
  have hm := h.tangent_bound hν ha hA hB hD
  refine ⟨smooth_drive hν h.regular.smooth h.regular.optical (contDiff_const.smul h.direction),
    fun x hx => ?_,fun x => (hm.bound x).trans (tiny hD).1,fun x y =>
      (hm.slope x y).trans (mul_le_mul_of_nonneg_right (tiny hD).1 dist_nonneg)⟩
  simp only [tangent,driveTest,Source.Insertion.drive,Pi.mul_apply,
    h.regular.support x hx.le,mul_zero,zero_mul]

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
