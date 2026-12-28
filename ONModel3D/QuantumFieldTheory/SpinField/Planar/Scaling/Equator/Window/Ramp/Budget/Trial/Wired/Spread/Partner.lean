module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Background

/-! A local estimate in a free graph supplies many partners
in a second graph. Only ordinary responses must be comparable above.
The three-point function with a repeated site is used from below. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram XY
open Thermal.Length.Arrival (four four_nonneg)
open Current.Twist.Row Current.Twist.Row.Label.Diagonal

variable {I E J R α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    [Fintype J] [Fintype R] [DecidableEq J]

structure Lift (G : Graph I E) (A : Graph J R) (D : Finset α) (P : α → I)
    (Q : α → J) (a : J) (K : ℝ) : Prop where
  injective : Set.InjOn Q D
  positive : ∀ i ∈ D, 0 < response A 1 a (Q i)
  ratio : ∀ i ∈ D, ∀ j ∈ D, response A 1 a (Q i) ≤ K * response A 1 a (Q j)
  lower : ∀ i ∈ D, ∀ j ∈ D, response G 1 (P i) (P j) ≤ response A 1 (Q i) (Q j)
  upper : ∀ i ∈ D, ∀ j ∈ D, response A 1 (Q i) (Q j) ≤ K * response G 1 (P i) (P j)
  pair : ∀ i ∈ D, ∀ u ∈ D, ∀ v ∈ D,
    four G (P u) (P v) (P i) (P i) 1 ≤ four A (Q u) (Q v) (Q i) (Q i) 1

def step (K : ℝ) : ℝ := 2 * moveCost K * K^2

theorem step_pos {K : ℝ} (h : 1 ≤ K) : 0 < step K :=
  mul_pos (mul_pos (by norm_num) (moveCost_pos h)) (pow_pos (zero_lt_one.trans_le h) _)

variable {G : Graph I E} {A : Graph J R} {D B V F : Finset α} {P : α → I}
    {Q : α → J} {a : J} {K g b : ℝ} {i j : α}
    (h : Local G 1 D P B K g b) (t : Lift G A D P Q a K)

namespace Lift

include t

theorem leg (hi : i ∈ D) (s : Label.Diagonal.Spread G 1 D P B K g b i V)
    (hj : j ∈ D) (hj' : j ∈ V) (hk : 0 ≤ K) :
    response A 1 (Q j) (Q i) ≤ K^2 * g :=
  (t.upper j hj i hi).trans ((mul_le_mul_of_nonneg_left (s.leg j hj') hk).trans_eq
    (by rw [sq, mul_assoc]))

include h

theorem partners (hi : i ∈ D) (s : Label.Diagonal.Spread G 1 D P B K g b i V) :
    ∃ F ⊆ D, F ⊆ V ∧ 5 * (D.card:ℝ) ≤ 8 * F.card ∧
      ∀ j ∈ F, b * response A 1 a (Q i) ≤ step K * four A a (Q j) (Q i) (Q i) 1 := by
  obtain ⟨U,hu,hv,hsize⟩ := s.cover
  by_cases hall : ∀ j ∈ U, b * response A 1 a (Q i) ≤ step K * four A a (Q j) (Q i) (Q i) 1
  · exact ⟨U,hu,hv,by linarith only [hsize,h.card_pos],hall⟩
  push Not at hall
  obtain ⟨z,hz,hbad⟩ := hall
  let F := U.filter fun u => response G 1 (P u) (P z) ≤ cap K * g
  have hf : F ⊆ U := Finset.filter_subset _ _
  refine ⟨F, hf.trans hu, hf.trans hv, ?_, ?_⟩
  · have hm : loss K * U.card ≤ loss K * F.card + D.card :=
      h.trim_row (hu.trans h.inside) (h.inside (hu hz))
    apply le_of_mul_le_mul_left _ (loss_pos h.one)
    linarith only [hm, mul_le_mul_of_nonneg_left hsize (loss_pos h.one).le,
      mul_le_mul_of_nonneg_right (loss_lower h.one) h.card_pos.le]
  intro j hj
  have hj' := hf hj
  have hlo := h.lower j (h.inside (hu hj')) i (h.inside hi)
  have hpair := h.move hi s (h.positive.trans_le hlo) (hv hz)
    ((Finset.mem_filter.mp hj).2.trans (mul_le_mul_of_nonneg_left hlo (cap_pos h.one).le))
  have hp := moveCost_pos h.one
  have hl := (mul_le_mul_of_nonneg_left hlo h.double.le).trans (hpair.trans
    (mul_le_mul_of_nonneg_left (t.pair i hi j (hu hj') z (hu hz)) hp.le))
  have ht := (triangle A 1 a (u := Q j) (v := Q z) (i := Q i) rfl rfl rfl).trans
    (add_le_add (mul_le_mul_of_nonneg_left (t.leg hi s (hu hz) (hv hz) h.pos.le)
      (four_nonneg ..)) (mul_le_mul_of_nonneg_left (t.leg hi s (hu hj') (hv hj') h.pos.le)
      (four_nonneg ..)))
  apply le_of_mul_le_mul_left _ h.positive
  unfold step at hbad ⊢
  linarith only [mul_le_mul_of_nonneg_right hl (t.positive i hi).le,
    mul_le_mul_of_nonneg_left ht hp.le, mul_lt_mul_of_pos_left hbad h.positive]

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread
end
