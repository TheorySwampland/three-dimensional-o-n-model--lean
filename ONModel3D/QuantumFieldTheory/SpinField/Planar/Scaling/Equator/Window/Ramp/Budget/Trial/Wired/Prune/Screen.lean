module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Loss.Route

/-! Stop at the first of two terminals. Before this time either
terminal can be erased, according to which one the path reaches. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Prune

open MeasureTheory NonGaussian.Bridge Thermal.Length.Arrival
open Thermal.Length.Weak (arrival_delete terminal_visit)
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : NonGaussian.Bridge.Graph V E) {q s : V → ℝ} {A : V → Prop} {b c : V}

private theorem before (hq : 0 ≤ q) (hQ : q ≤ 1) (x : V) (hb : A b)
    (ht : ∀ i, ¬ A i → q i = 1) :
    enter G 1 x A (fun j r => ENNReal.ofReal (response G (q*r) j b)) ≤
      ENNReal.ofReal (response G q x b) := by
  rw [← terminal_visit G hq x hb, visit_self G hq]
  refine tsum_le_tsum fun p => arrival_delete G hq hQ x p.val.2 (u := p.val.1)
    (fun i hi => ht i (p.property.2.1 i hi))
    (F := fun r => ENNReal.ofReal (response G r p.val.2 b)) ?_
  exact (continuous_response G _ _).measurable.ennreal_ofReal

theorem screen (hq : 0 ≤ q) (hQ : q ≤ 1) (hs : 0 ≤ s) (hS : s ≤ 1)
    (hb : q b = 1) (hc : s c = 1)
    (ht : ∀ i, i ≠ b → i ≠ c → q i = 1 ∧ s i = 1) (x : V) :
    response G 1 x b ≤ response G q x b + response G s x c * response G 1 c b := by
  let T (i : V) := i = b ∨ i = c
  let F (j : V) (r : V → ℝ) := ENNReal.ofReal (response G (q*r) j b)
  let H (j : V) (r : V → ℝ) := ENNReal.ofReal (response G (s*r) j c)
  let d := ENNReal.ofReal (response G 1 c b)
  have hf (j) : Measurable (F j) :=
    (continuous_response G _ _).measurable.ennreal_ofReal.comp (measurable_const.mul measurable_id)
  have hh (j) : Measurable (H j) :=
    (continuous_response G _ _).measurable.ennreal_ofReal.comp (measurable_const.mul measurable_id)
  have h₀ (i) (hi : ¬ T i) : q i = 1 ∧ s i = 1 :=
    ht i (fun h => hi (.inl h)) (fun h => hi (.inr h))
  have h₁ : enter G 1 x T F ≤ ENNReal.ofReal (response G q x b) :=
    before G hq hQ x (.inl rfl) (fun i hi => (h₀ i hi).1)
  have h₂ : enter G 1 x T H ≤ ENNReal.ofReal (response G s x c) :=
    before G hs hS x (.inr rfl) (fun i hi => (h₀ i hi).2)
  have h₃ := response_nonneg G 1 c b
  have h₄ := response_nonneg G q x b
  rw [mul_comm _ (response G 1 c b)]
  apply (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg h₄ (mul_nonneg h₃ (response_nonneg ..)))).mp
  rw [ENNReal.ofReal_add h₄ (mul_nonneg h₃ (response_nonneg ..)), ENNReal.ofReal_mul h₃]
  refine le_trans ?_ (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ d from zero_le)))
  rw [← terminal_visit G zero_le_one x (show T b from .inl rfl), visit_self G zero_le_one,
    ← enter_mul G d hh, ← enter_add G hf (fun j => (hh j).const_mul d)]
  refine enter_mono G zero_le_one ?_
  intro j hj r hr hu he
  rcases hj with h|h
  · subst j
    refine le_trans ?_ (le_add_of_nonneg_right zero_le)
    unfold F
    rw [response_self G hr, response_self G (mul_nonneg hq hr), Pi.mul_apply,hb,one_mul]
  · subst j
    refine le_trans ?_ (le_add_of_nonneg_left zero_le)
    unfold H d
    rw [response_self G (mul_nonneg hs hr),Pi.mul_apply,hc,one_mul,
      he c (.inr rfl),Pi.one_apply,ENNReal.ofReal_one,mul_one]
    exact ENNReal.ofReal_le_ofReal (response_mono G hu _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Prune
