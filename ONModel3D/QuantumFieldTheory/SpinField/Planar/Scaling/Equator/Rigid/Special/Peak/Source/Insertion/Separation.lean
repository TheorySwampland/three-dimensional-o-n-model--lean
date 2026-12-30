module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Plateau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the two inverse powers in the density estimate. The
loss is a single constant depending only on the squared chord cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Cap
open Equator.Quiet.Sphere (chord)

def loss (ε : ℝ) : ℝ := 1 + singular (min (ε/4) ((ε/4)^2)) / singular 4

variable {ε : ℝ} {z q : Point 2} {M K : ℝ}

theorem loss_one (hε : 0 < ε) : 1 ≤ loss ε := by
  unfold loss singular
  exact le_add_of_nonneg_right (by positivity)

private theorem singular_antitone {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    singular b ≤ singular a :=
  Real.rpow_le_rpow_of_nonpos ha hb (by norm_num)

private theorem retain {x y t : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (h : |K| ≤ M * (singular x + singular y))
    (hx : x ∈ Ioc (0 : ℝ) 4) (ht : t ≤ 1)
    (hy : t ≠ 0 → min (ε/4) ((ε/4)^2) ≤ y) :
    |K| * t ≤ (M * loss ε) * singular x := by
  have hs : 0 < singular 4 := Real.rpow_pos_of_pos (by norm_num) _
  have hl := singular_antitone hx.1 hx.2
  by_cases h₀ : t = 0
  · rw [h₀, mul_zero]
    exact mul_nonneg (mul_nonneg hM (zero_le_one.trans (loss_one hε))) (hs.le.trans hl)
  have hd : 0 < min (ε/4) ((ε/4)^2) := by positivity
  have hn : 0 ≤ singular (min (ε/4) ((ε/4)^2)) := Real.rpow_nonneg hd.le _
  have he := (singular_antitone hd (hy h₀)).trans
    (show singular (min (ε/4) ((ε/4)^2)) ≤
      singular (min (ε/4) ((ε/4)^2)) / singular 4 * singular x by
        simpa only [div_mul_cancel₀ _ hs.ne'] using mul_le_mul_of_nonneg_left hl
          (div_nonneg hn hs.le))
  refine ((mul_le_of_le_one_right (abs_nonneg _) ht).trans h).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hM).trans_eq (by unfold loss; ring)

theorem separation_bound (hε : 0 < ε) (hz : ε ≤ chord 0 z) (hM : 0 ≤ M)
    (hq : q ≠ 0) (hq' : q ≠ z)
    (h : |K| ≤ M * (singular (chord 0 q) + singular (chord z q))) (b : Point 2 → ℝ) :
    |(b q - b z * plateau ε q) * K| ≤ M * loss ε * oscillation z b q := by
  have hp : plateau ε q ∈ Icc (0 : ℝ) 1 := outside_mem _ _
  apply plateau_bound
  · refine retain hε hM h ⟨chord_positive hq.symm, (chord_mem _ _).2⟩
      (sub_le_self _ hp.1) fun ht => ?_
    exact (min_le_right ..).trans (plateau_far_second hε hz (Ne.symm (sub_ne_zero.mp ht)))
  · rw [add_comm] at h
    refine retain hε hM h ⟨chord_positive hq'.symm, (chord_mem _ _).2⟩ hp.2 fun ht => ?_
    exact (min_le_left ..).trans (plateau_far_first hε ht)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
