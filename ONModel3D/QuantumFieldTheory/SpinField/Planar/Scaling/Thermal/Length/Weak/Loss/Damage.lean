module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Loss.Leg

/-! Sum the first-entrance comparison over two independently
sampled labels. No injectivity or strict positivity of their response
is required. The clock remains an unnormalized sum of pair losses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge Arrival
open scoped ENNReal

namespace Loss

variable {I E α : Type} [Fintype I] [Fintype E] (G : Bridge.Graph I E)
    (q : I → ℝ) (T : Finset α) (P : α → I)

def damage (r : I → ℝ) : ℝ :=
  ∑ i ∈ T, ∑ j ∈ T, (response G q (P i) (P j) - response G r (P i) (P j))

theorem damage_nonneg {r : I → ℝ} (hr : r ≤ q) : 0 ≤ damage G q T P r :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    sub_nonneg.mpr (response_mono G hr _ _)

theorem damage_anti : Antitone (damage G q T P) := by
  intro p r hr
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    sub_le_sub_left (response_mono G hr _ _) _

theorem damage_continuous : Continuous (damage G q T P) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.sub (continuous_response ..)

variable [DecidableEq I]

def incurred (a b : I) : ℝ≥0∞ :=
  enter G q a (· = b) (fun k r =>
    ENNReal.ofReal (response G r k b) * ENNReal.ofReal (damage G q T P r))

variable {q}

theorem incurred_sum (hq : 0 ≤ q) (a b : I) :
    incurred G q T P a b = ∑ i ∈ T, ∑ j ∈ T, leg G q a b (P i) (P j) := by
  let F (i j : α) (k : I) (r : I → ℝ) :=
    ENNReal.ofReal (response G r k b) *
      ENNReal.ofReal (response G q (P i) (P j) - response G r (P i) (P j))
  have hm (i j : α) (k : I) : Measurable (F i j k) :=
    (continuous_response G k b).measurable.ennreal_ofReal.mul
      (continuous_const.sub (continuous_response G (P i) (P j))).measurable.ennreal_ofReal
  have hn (i : α) (k : I) : Measurable (fun r => ∑ j ∈ T, F i j k r) :=
    Finset.measurable_sum T fun j _ => hm i j k
  have hs (k : I) (r : I → ℝ) (hr : r ≤ q) :
      ENNReal.ofReal (response G r k b) * ENNReal.ofReal (damage G q T P r) =
        ∑ i ∈ T, ∑ j ∈ T, F i j k r := by
    have he (i j : α) := sub_nonneg.mpr (response_mono G hr (P i) (P j))
    rw [damage,ENNReal.ofReal_sum_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => he i j)]
    simp_rw [fun i => ENNReal.ofReal_sum_of_nonneg (s := T) (fun j _ => he i j),
      Finset.mul_sum]
    rfl
  have hj := enter_sum G (q := q) (a := a) (A := (· = b)) T
    (F := fun i k r => ∑ j ∈ T, F i j k r) hn
  refine Eq.trans ?_ (hj.trans ?_)
  · exact le_antisymm (enter_mono G hq fun k _ r _ hu _ => (hs k r hu).le)
      (enter_mono G hq fun k _ r _ hu _ => (hs k r hu).ge)
  · exact Finset.sum_congr rfl fun i _ => enter_sum G T (hm i)

theorem incurred_finite (hq : 0 ≤ q) (a b : I) : incurred G q T P a b ≠ ⊤ := by
  rw [incurred_sum G T P hq]
  exact ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun j _ =>
    leg_finite G hq a b (P i) (P j)

theorem incurred_real (hq : 0 ≤ q) (a b : I) :
    (incurred G q T P a b).toReal = ∑ i ∈ T, ∑ j ∈ T, (leg G q a b (P i) (P j)).toReal := by
  rw [incurred_sum G T P hq,ENNReal.toReal_sum (fun i _ =>
    ENNReal.sum_ne_top.mpr fun j _ => leg_finite G hq a b (P i) (P j))]
  exact Finset.sum_congr rfl fun i _ =>
    ENNReal.toReal_sum fun j _ => leg_finite G hq a b (P i) (P j)

theorem incurred_le {u : I → ℝ} {b : I} (hq : 0 ≤ q) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (ht : ∀ i, i ≠ b → u i = 1) (a : I) {f : ℝ}
    (hm : ∀ i ∈ T, response G q (P i) b ≤ f) :
    (incurred G q T P a b).toReal ≤
      T.card * f * ∑ i ∈ T, response G (u*q) a (P i) := by
  let D (i : α) := response G (u*q) a (P i)
  have hd (i) : 0 ≤ D i := response_nonneg ..
  have hl (i : α) (hi : i ∈ T) (j : α) (hj : j ∈ T) :
      2 * (leg G q a b (P i) (P j)).toReal ≤ f * D j + f * D i :=
    (leg_bound G hq hu hu' ht a (P i) (P j)).trans
      (add_le_add (mul_le_mul_of_nonneg_right (hm i hi) (hd j))
        (mul_le_mul_of_nonneg_right (hm j hj) (hd i)))
  have h := Finset.sum_le_sum (s := T) fun i hi =>
    Finset.sum_le_sum (s := T) (hl i hi)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h
  rw [incurred_real G T P hq]
  dsimp only [D] at h
  linarith only [h]

end Loss
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
