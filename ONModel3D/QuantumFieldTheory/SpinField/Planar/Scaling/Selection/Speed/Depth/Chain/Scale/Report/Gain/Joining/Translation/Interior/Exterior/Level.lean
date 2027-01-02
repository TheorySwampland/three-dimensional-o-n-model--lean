module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Select the last enclosing radius by a geometric progression. All earlier templates are far enough from the same source to use inversion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Network Network.Flow Network.Flow.Room
open QFTInfra.Foundation (Point radius)
open Network.Flow.Mark.Book (sphere)
open Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route (hit)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {q s : Flow.Sphere} {w : Flow.Family} {y : Point 2} {L R : ℝ} {n : ℕ}

set_option maxHeartbeats 850000

def margin (F : Frame κ) (T : Tuning κ) (R : ℝ) :=
  max (max R 2) (2*reduction F T)

theorem margin_two (F : Frame κ) (T : Tuning κ) (R : ℝ) :
    2 ≤ margin F T R := (le_max_right ..).trans (le_max_left ..)

theorem margin_pos (F : Frame κ) (T : Tuning κ) (R : ℝ) :
    0 < margin F T R := zero_lt_two.trans_le (margin_two ..)

structure Level (F : Frame κ) (T : Tuning κ) (R : ℝ) (q : Flow.Sphere)
    (y : Point 2) (n : ℕ) : Prop where
  lower : margin F T R * (Room.top F.ratio q n).2.val ≤ QFTInfra.Foundation.radius (y-q.1)
  upper : QFTInfra.Foundation.radius (y-q.1) ≤ margin F T R * F.ratio.val * (Room.top F.ratio q n).2.val

theorem choose_level (hf : Fit F) (hy : margin F T R * q.2.val ≤ QFTInfra.Foundation.radius (y-q.1)) :
    ∃ n, Level F T R q y n := by
  have hp := mul_pos (margin_pos F T R) q.2.property
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_div hp).mpr hy) (of_fit hf).large
  refine ⟨n,?_⟩
  constructor
  · rw [top_val]
    exact (le_of_eq (by ring)).trans ((le_div_iff₀ hp).mp hn)
  rw [top_val]
  refine ((div_lt_iff₀ hp).mp hn').le.trans_eq ?_
  rw [pow_succ]
  ring

variable (h : Level F T R q y n)
include h

theorem Level.miss : hit y q = false := by
  have h₀ : 1 ≤ margin F T R := one_le_two.trans (margin_two ..)
  have h₁ := (line_out F.ratio_ge q n).le.trans
    ((le_mul_of_one_le_left (Room.top F.ratio q n).2.property.le h₀).trans h.lower)
  exact decide_eq_false (not_lt.mpr h₁)

theorem Level.scale {j : ℕ} (hj : j ≤ n) :
    margin F T R * (sphere F.ratio q j).2.val ≤ QFTInfra.Foundation.radius (y-q.1) := by
  refine le_trans ?_ h.lower
  rw [top_val]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ F.ratio_ge hj) q.2.property.le)
    (margin_pos ..).le

theorem Level.misses (j : ℕ) (hj : j < n) :
    hit y (sphere F.ratio q j) = false :=
  decide_eq_false (not_lt.mpr ((le_mul_of_one_le_left (sphere F.ratio q j).2.property.le
    (one_le_two.trans (margin_two ..))).trans (h.scale hj.le)))

theorem Level.template (hq : q.1 = 0) (j : ℕ) (hj : j < n) :
    R * (sphere F.ratio q j).2.val ≤ QFTInfra.Foundation.radius y := by
  have hh := h.scale hj.le
  rw [hq,sub_zero] at hh
  exact (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_left ..))
    (sphere F.ratio q j).2.property.le).trans hh

theorem Level.twice :
    2*(Room.top F.ratio q n).2.val ≤ QFTInfra.Foundation.radius (y-(Room.top F.ratio q n).1) :=
  (mul_le_mul_of_nonneg_right (margin_two ..) (Room.top F.ratio q n).2.property.le).trans h.lower

theorem Level.large :
    2*reduction F T*(Room.top F.ratio q n).2.val ≤ QFTInfra.Foundation.radius (y-(Room.top F.ratio q n).1) :=
  (mul_le_mul_of_nonneg_right (le_max_right ..) (Room.top F.ratio q n).2.property.le).trans h.lower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
