module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Distance

/-! Two fixed external magnetic points are allowed. Their positions
do not occur in the constant. Every point on the graph contributes
the square of one magnetic factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

def fee (β : ℝ) (x y : Point 2) := ENNReal.ofReal (weight β x y) ^ 2

def root (β : ℝ) (a b x : Point 2) := max (fee β a x) (fee β b x)

def cost (β R : ℝ) := amount β R + amount β R

variable {β : ℝ} {n : ℕ}

theorem cost_finite (hb : β < 3/4) (R : ℝ) : cost β R ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨amount_finite hb R, amount_finite hb R⟩

theorem fee_measurable (β : ℝ) : Measurable (Function.uncurry (fee β)) :=
  (weight_measurable β).ennreal_ofReal.pow_const _

theorem fee_left (β : ℝ) (a : Point 2) : Measurable (fee β a) :=
  Measurable.of_uncurry_left (f := fee β) (x := a) (fee_measurable β)

theorem fee_bound (hb : 0 ≤ β) (R : ℝ) (x : Point 2) :
    (∫⁻ y, (fee β x y)^2 ∂box R) ≤ amount β R := by
  simp only [fee, ← pow_mul]
  exact weight_bound hb R x

theorem root_bound (hb : 0 ≤ β) (R : ℝ) (a b : Point 2) :
    (∫⁻ y, (root β a b y)^2 ∂box R) ≤ cost β R := by
  refine (lintegral_mono (g := fun y => (fee β a y)^2 + (fee β b y)^2) fun y => ?_).trans ?_
  · rw [root, max_pow]
    exact max_le le_self_add le_add_self
  rw [lintegral_add_left (show Measurable (fun y => (fee β a y)^2) from (fee_left β a).pow_const _)]
  exact add_le_add (fee_bound hb R a) (fee_bound hb R b)

theorem fee_ge (β : ℝ) (x y : Point 2) : 1 ≤ fee β x y := by
  rw [fee]
  exact one_le_pow₀ (ENNReal.one_le_ofReal.mpr (weight_one β x y))

def prices (hb : 0 ≤ β) (R : ℝ) (a b : Point 2) : Prices (box R) (cost β R) where
  one := root β a b
  pair := fee β
  one_ge x := (fee_ge β a x).trans (le_max_left ..)
  pair_ge := fee_ge β
  symmetric x y := by rw [fee, fee, weight_comm β x y]
  measurable_one :=
    (fee_left β a).max (fee_left β b)
  measurable_pair := fee_measurable β
  square_one := root_bound hb R a b
  square_pair x := (fee_bound hb R x).trans le_self_add

theorem charges (hb : 0 ≤ β) (R : ℝ) (a b : Point 2) (x : Config 2 n)
    (i : Fin n) {f : ℝ} (h : f ≤ weight β a (x i) ∨ f ≤ weight β b (x i) ∨
      ∃ j, j ≠ i ∧ f ≤ weight β (x j) (x i)) :
    ENNReal.ofReal f ^ 2 ≤ ∑ j, (prices hb R a b).ticket x i j := by
  have he (j : Fin n) := Finset.single_le_sum
    (f := (prices hb R a b).ticket x i) (fun _ _ => bot_le) (Finset.mem_univ j)
  have h₁ : root β a b (x i) ≤ ∑ j, (prices hb R a b).ticket x i j := by
    have h₂ := he i
    rw [Prices.ticket, ite_eq_left rfl] at h₂
    exact h₂
  rcases h with h|h|⟨j, hj, h⟩
  · exact (pow_le_pow_left' (ENNReal.ofReal_le_ofReal h) 2).trans ((le_max_left ..).trans h₁)
  · exact (pow_le_pow_left' (ENNReal.ofReal_le_ofReal h) 2).trans ((le_max_right ..).trans h₁)
  have h₂ := he j
  rw [Prices.ticket, ite_eq_right hj, (prices hb R a b).symmetric] at h₂
  exact (pow_le_pow_left' (ENNReal.ofReal_le_ofReal h) 2).trans h₂


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
