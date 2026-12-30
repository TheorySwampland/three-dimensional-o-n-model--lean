module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two marked points on a centred transverse circle, with
height prescribed by the curvature. Their separation stays
uniform as the curvature tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Axis

open Metric Real
open scoped Classical

def level (d : ℝ) := 3*d/5

def height (a r : ℝ) := -a*r^2/2

def base (a r : ℝ) := √(r^2 - (height a r)^2)

def points (a r : ℝ) : Finset ℂ :=
  {⟨base a r,height a r⟩,⟨-base a r,height a r⟩}

structure Band (a d : ℝ) : Prop where
  curvature : |a| ≤ 11
  size : 0 < d
  small : d ≤ 1/100

variable {a d r : ℝ} {z w : ℂ}

theorem on_iff : z ∈ points a r ↔
    |z.re| = base a r ∧ z.im = height a r := by
  rw [points,Finset.mem_insert,Finset.mem_singleton]
  have h : 0 ≤ base a r := sqrt_nonneg _
  constructor
  · rintro (rfl|rfl)
    · exact ⟨abs_of_nonneg h,rfl⟩
    exact ⟨(abs_neg _).trans (abs_of_nonneg h),rfl⟩
  rintro ⟨hx,hy⟩
  rcases le_total 0 z.re with hp|hp
  · exact Or.inl (Complex.ext ((abs_of_nonneg hp).symm.trans hx) hy)
  exact Or.inr (Complex.ext (by change z.re = -base a r; rw [← hx,abs_of_nonpos hp,neg_neg]) hy)

theorem count (a r : ℝ) : (points a r).card ≤ 2 :=
  (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])

theorem square (z : ℂ) : |z.re|^2 + z.im^2 = ‖z‖^2 := by
  rw [sq_abs,Complex.sq_norm,Complex.normSq_apply,sq,sq]

namespace Band

variable (h : Band a d)
include h

theorem product : |a| * d ≤ 1 := by
  linarith only [mul_le_mul_of_nonneg_right h.curvature h.size.le,h.small]

theorem mid : d/2 < level d ∧ level d < 3*d/4 := by
  unfold level
  constructor <;> linarith only [h.size]

theorem positive : 0 < level d := (half_pos h.size).trans h.mid.1

theorem upper : level d ≤ d := by linarith only [h.mid.2,h.size]

theorem low : |height a (level d)| ≤ level d/2 := by
  have he := (mul_le_mul_of_nonneg_left h.upper (abs_nonneg a)).trans h.product
  rw [height,abs_div,abs_mul,abs_neg,
    show |(level d)^2| = (level d)^2 from abs_of_nonneg (sq_nonneg _),
    show |(2:ℝ)| = 2 from abs_of_pos two_pos]
  linarith only [mul_le_mul_of_nonneg_right he h.positive.le]

theorem wide : (level d/2)^2 ≤ (level d)^2 - (height a (level d))^2 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) h.low 2
  rw [sq_abs] at he
  linarith only [he,sq_nonneg (level d)]

theorem base_sq : (base a (level d))^2 = (level d)^2 - (height a (level d))^2 :=
  sq_sqrt ((sq_nonneg _).trans h.wide)

theorem base_lower : d/4 ≤ base a (level d) := by
  have hh := le_trans h.wide h.base_sq.symm.le
  have he : level d/2 ≤ base a (level d) := (sq_le_sq₀ (half_pos h.positive).le (sqrt_nonneg _)).mp hh
  linarith only [he,h.mid.1]

theorem radius (hz : z ∈ points a (level d)) : dist z 0 = level d := by
  obtain ⟨hr,hi⟩ := on_iff.mp hz
  rw [dist_zero_right,← sq_eq_sq₀ (norm_nonneg _) h.positive.le,← square,hr,hi,h.base_sq]
  ring

theorem separation (hz : z ∈ points a (level d)) (hw : w ∈ points a (level d))
    (hne : z ≠ w) : d/2 ≤ dist z w := by
  rw [dist_eq_norm]
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  rw [Complex.sub_re]
  rw [points,Finset.mem_insert,Finset.mem_singleton] at hz hw
  rcases hz with rfl|rfl <;> rcases hw with rfl|rfl
  · exact (hne rfl).elim
  · exact le_trans (by
                       change d/2 ≤ base a (level d) - -base a (level d)
                       linarith only [h.base_lower]) (le_abs_self _)
  · exact le_trans (by
                       change d/2 ≤ -(-base a (level d) - base a (level d))
                       linarith only [h.base_lower]) (neg_le_abs _)
  · exact (hne rfl).elim

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Axis
end
