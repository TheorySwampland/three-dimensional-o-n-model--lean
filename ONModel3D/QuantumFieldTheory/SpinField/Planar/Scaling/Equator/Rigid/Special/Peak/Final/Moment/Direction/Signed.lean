module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Window.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A signed unit sensor is a difference of two nonnegative unit sensors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)

variable {F : Frame} {w : Window} {f g k ω b W : Point 2 → ℝ} {x : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v : ℝ}

namespace Test

theorem compact (h : Test 1 x g) : CompactSource g := by
  have hc : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) h.localized
  have ht : Continuous g := regular_continuous (K := 1) fun y z _ => by
    simpa only [one_mul,div_one] using h.smooth y z
  exact ⟨ht.integrable_of_hasCompactSupport hc,hc⟩

theorem part (h : Test 1 x g) :
    Test 1 x (fun y => max (g y) 0) ∧ 0 ≤ (fun y => max (g y) 0) := by
  refine ⟨⟨fun _ hy => h.localized (fun hh => hy (by simp [hh])),
    fun y => ?_,fun y z => ?_⟩,fun y => le_max_right ..⟩
  · rw [abs_of_nonneg (le_max_right ..)]
    exact max_le ((le_abs_self _).trans (h.bounded y)) zero_le_one
  exact (abs_max_sub_max_le_abs ..).trans (h.smooth y z)

theorem minus (h : Test 1 x g) : Test 1 x (fun y => -g y) := by
  refine ⟨fun _ hy => h.localized (fun hh => hy (by simp [hh])),
    fun y => by rw [abs_neg]; exact h.bounded y,fun y z => ?_⟩
  rw [neg_sub_neg,abs_sub_comm]
  exact h.smooth y z

theorem split (h : Test 1 x g) :
    ∃ j k : Point 2 → ℝ, Test 1 x j ∧ 0 ≤ j ∧ Test 1 x k ∧ 0 ≤ k ∧ g = j-k := by
  refine ⟨_,_,h.part.1,h.part.2,h.minus.part.1,h.minus.part.2,?_⟩
  funext y
  simp only [Pi.sub_apply]
  rcases le_total 0 (g y) with hy|hy
  · rw [max_eq_left hy,max_eq_right (neg_nonpos.mpr hy),sub_zero]
  rw [max_eq_right hy,max_eq_left (neg_nonneg.mpr hy),zero_sub,neg_neg]

theorem shrink (h : Test 1 x g) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Test 1 x (t • g) := by
  refine ⟨fun _ hy => h.localized (fun hh => hy (by simp [hh])),fun y => ?_,fun y z => ?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (h.bounded y)
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (h.smooth y z)

end Test

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
