module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Entropy
import Mathlib.Tactic

/-! Choose a translate whose overlap with an accumulated nonnegative table is at most average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical

open MeasureTheory Finset
open scoped InnerProductSpace

namespace Sample

variable {T : Type} [AddCommGroup T] [Fintype T] {w : T → ℝ}

def slide (w : T → ℝ) (a i : T) := w (i - a)

theorem sum_slide (w : T → ℝ) (a : T) : ∑ i, slide w a i = ∑ i, w i :=
  Equiv.sum_comp (Equiv.subRight a) w

theorem sq_slide (w : T → ℝ) (a : T) : ∑ i, slide w a i ^ 2 = ∑ i, w i ^ 2 :=
  Equiv.sum_comp (Equiv.subRight a) (fun i => w i ^ 2)

theorem overlap (hw : ∑ i, w i = 1) (f : T → ℝ) :
    ∃ a, ∑ i, f i * slide w a i ≤ (∑ i, f i) / Fintype.card T := by
  have ht : (0 : ℝ) < Fintype.card T := by positivity
  have hs (i : T) : ∑ a, slide w a i = 1 :=
    (Equiv.sum_comp (Equiv.subLeft i) w).trans hw
  by_contra! h
  have he := sum_lt_sum_of_nonempty univ_nonempty fun a _ => h a
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ ht.ne', sum_comm] at he
  simp only [← mul_sum, hs, mul_one, lt_self_iff_false] at he

theorem next_cost {n : ℕ} {t v : ℝ} {f : T → ℝ} (ht : 0 ≤ t)
    (hw : ∑ i, w i = 1) (hv : ∑ i, w i ^ 2 ≤ v)
    (hf : ∑ i, f i = n*t)
    (hq : ∑ i, f i ^ 2 ≤ n*t^2*(v + n/Fintype.card T)) :
    ∃ a, ∑ i, (f i + t * slide w a i)^2 ≤ (n+1:ℕ)*t^2*(v + (n+1:ℕ)/Fintype.card T) := by
  obtain ⟨a,ha⟩ := overlap hw f
  rw [hf] at ha
  have he (i : T) : (f i + t * slide w a i)^2 =
      f i ^ 2 + 2 * t * (f i * slide w a i) + t ^ 2 * (slide w a i)^2 := by ring
  refine ⟨a, ?_⟩
  simp only [he, sum_add_distrib, ← mul_sum, sq_slide]
  refine (add_le_add (add_le_add hq (mul_le_mul_of_nonneg_left ha (by positivity)))
    (mul_le_mul_of_nonneg_left hv (sq_nonneg t))).trans ?_
  push_cast
  have hn := div_nonneg (sq_nonneg t) (Nat.cast_nonneg (α := ℝ) (Fintype.card T))
  simp only [div_eq_mul_inv] at hn ⊢
  linarith only [hn]

end Sample


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical
end
