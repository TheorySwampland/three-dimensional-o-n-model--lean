module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Smooth
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.PairingCoin
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.PairingRead
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The estimator as a quadratic polynomial of the visited coordinate, moderate.md, section 四,
paragraph 配对. Its coefficients read only the past, so a step sees it through the visited
coordinate alone, and the coins of the later visits can be averaged before the pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory

namespace Visit

variable {I C : Type} {n m : ℕ} (V : Visit I C n m)

/-- The inverse of the prediction where it is large. -/
def share (ω : Fin n → Bool) (i : Fin n) (z : Table I C) : ℝ :=
  if V.l ≤ V.x i ω z then (V.x i ω z)⁻¹ else 0

def lin (ω : Fin n → Bool) (i : Fin n) (z : Table I C) : ℝ :=
  2 * (1 - if ω i then 1 / V.p else 0) * (V.d i ω z * V.share ω i z)

def quad (ω : Fin n → Bool) (i : Fin n) (z : Table I C) : ℝ :=
  (if ω i then 1 / V.p else 0) * (V.x i ω z * V.share ω i z) + (1 - V.x i ω z * V.share ω i z)

/-- The derivative of the estimator in the visited coordinate. -/
def slope (ω : Fin n → Bool) (i : Fin n) (z : Table I C) : ℝ :=
  V.lin ω i z + 2 * V.quad ω i z * V.height i z

variable {V} [DecidableEq I] [DecidableEq C] {D : Data I C} {K : ℝ}

namespace Valid

theorem share_cases (hV : V.Valid D K) (ω : Fin n → Bool) (i : Fin n) (z : Table I C) :
    (V.l ≤ V.x i ω z ∧ 0 < V.x i ω z ∧ V.share ω i z = (V.x i ω z)⁻¹) ∨
      (¬V.l ≤ V.x i ω z ∧ V.share ω i z = 0) := by
  by_cases h : V.l ≤ V.x i ω z
  · exact .inl ⟨h, hV.l_pos.trans_le h, ite_eq_left h⟩
  · exact .inr ⟨h, ite_eq_right h⟩

theorem guess_eq (hV : V.Valid D K) (ω : Fin n → Bool) (i : Fin n) (z : Table I C) :
    V.guess ω i z = V.lin ω i z * V.height i z + V.quad ω i z * V.height i z ^ 2 := by
  unfold guess lin quad
  rcases hV.share_cases ω i z with ⟨h, h0, e⟩ | ⟨h, e⟩
  · rw [e, ite_eq_left h, mul_inv_cancel₀ h0.ne']
    ring
  · rw [e, ite_eq_right h]
    ring

theorem tame_x (hV : V.Valid D K) (ω : Fin n → Bool) (i : Fin n) : Tame (V.x i ω) :=
  ⟨hV.measurable_x i ω, 1, fun z _ =>
    abs_le.2 ⟨by linarith [hV.x_nonneg i ω z], hV.x_le_one i ω z⟩⟩

theorem tame_d (hV : V.Valid D K) (ω : Fin n → Bool) (i : Fin n) : Tame (V.d i ω) :=
  ⟨hV.measurable_d i ω, 1, fun z _ => hV.d_le_one i ω z⟩

theorem tame_share (hV : V.Valid D K) (ω : Fin n → Bool) (i : Fin n) : Tame (V.share ω i) := by
  refine ⟨Measurable.ite (measurableSet_le measurable_const (hV.measurable_x i ω))
    (hV.measurable_x i ω).inv measurable_const, V.l⁻¹, fun z _ => ?_⟩
  rcases hV.share_cases ω i z with ⟨h, h0, e⟩ | ⟨h, e⟩
  · rw [e, abs_of_pos (inv_pos.2 h0)]
    exact inv_anti₀ hV.l_pos h
  · rw [e, abs_zero]
    exact (inv_pos.2 hV.l_pos).le

theorem tame_lin (hV : V.Valid D K) (ω : Fin n → Bool) (i : Fin n) : Tame (V.lin ω i) :=
  ((hV.tame_d ω i).mul (hV.tame_share ω i)).const_mul _

theorem tame_quad (hV : V.Valid D K) (ω : Fin n → Bool) (i : Fin n) : Tame (V.quad ω i) := by
  have h := (hV.tame_x ω i).mul (hV.tame_share ω i)
  exact (h.const_mul _).add ((Tame.const 1).sub h)

omit [DecidableEq I] [DecidableEq C] in
theorem tame_height (i : Fin n) : Tame (V.height i) := .coordinate _

theorem tame_slope (hV : V.Valid D K) (ω : Fin n → Bool) (i : Fin n) : Tame (V.slope ω i) :=
  (hV.tame_lin ω i).add (((hV.tame_quad ω i).const_mul 2).mul (tame_height i))

theorem tame_guess (hV : V.Valid D K) (ω : Fin n → Bool) (i : Fin n) : Tame (V.guess ω i) := by
  rw [show V.guess ω i = _ from funext (hV.guess_eq ω i)]
  exact ((hV.tame_lin ω i).mul (tame_height i)).add
    ((hV.tame_quad ω i).mul ((tame_height i).pow 2))

variable [Fintype I]

/-- The pairing with a step which is not earlier than the visit. -/
theorem pair_late (hD : D.Valid) (hV : V.Valid D K) {ω : Fin n → Bool} {i j : Fin n} {r : Fin 3}
    {k : Fin (m + 1)} (hr : r = 0 → i ≤ j) {w w' : Table I C → ℝ}
    (hw : Smooth ((V.scheme ω).coord (slot r j k)) w w')
    (h0 : ∀ z, z ∉ (V.scheme ω).act (slot r j k) → w z = 0 ∧ w' z = 0) :
    ∫ z, V.guess ω i z * D.flux ((V.scheme ω).coord (slot r j k)) w w' z ∂D.law =
      ∫ z, D.mag ((V.scheme ω).coord (slot r j k)).1 z * w z *
        ((if (V.site i, V.axes 0) = (V.scheme ω).coord (slot r j k) then 1 else 0) *
          V.slope ω i z) ∂D.law := by
  set κ := (V.scheme ω).coord (slot r j k) with hκ
  set O := (V.scheme ω).act (slot r j k) with hO
  have hm : MeasurableSet O := hV.measurable_act ω _
  have still (f : ℝ → ℝ → ℝ) (hf : Tame fun z => f (V.x i ω z) (V.d i ω z)) (g g')
      (hg : Smooth κ g g') :
      Smooth κ (fun z => O.indicator (fun z => f (V.x i ω z) (V.d i ω z)) z * g z)
        fun z => O.indicator (fun z => f (V.x i ω z) (V.d i ω z)) z * g' z := by
    refine Smooth.still_mul (hf.indicator hm) (fun z t => ?_) hg
    by_cases hz : z ∈ O
    · have h := hV.update_eq (hV.coord_notMem hr hz) t
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem ((hV.act_update ω _ z t).2 hz), h.1, h.2]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt (hV.act_update ω _ z t).1 hz)]
  have hY : Smooth κ (V.height i) fun _ => if (V.site i, V.axes 0) = κ then 1 else 0 :=
    .coordinate_ite _ _
  have h1 := still (fun x d => 2 * (1 - if ω i then 1 / V.p else 0) *
    (d * if V.l ≤ x then x⁻¹ else 0)) (hV.tame_lin ω i) _ _ hY
  have h2 := still (fun x _ => (if ω i then 1 / V.p else 0) * (x * if V.l ≤ x then x⁻¹ else 0) +
    (1 - x * if V.l ≤ x then x⁻¹ else 0)) (hV.tame_quad ω i) _ _ (hY.mul hY)
  have key := hD.pair (h1.add h2) hw
  refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_))
    (key.trans (integral_congr_ae (.of_forall fun z => ?_)))
  · by_cases hz : z ∈ O
    · simp only [Set.indicator_of_mem hz, hV.guess_eq, lin, quad, share]
      ring
    · simp [Data.flux, h0 z hz]
  · by_cases hz : z ∈ O
    · simp only [Set.indicator_of_mem hz, slope, lin, quad, share]
      ring
    · simp [h0 z hz]

omit [Fintype I] in
/-- The average of the estimator over its own coin. -/
theorem guess_mean (hV : V.Valid D K) (ω : Fin n → Bool) (i : Fin n) (z : Table I C) :
    V.p * V.guess (Function.update ω i true) i z +
      (1 - V.p) * V.guess (Function.update ω i false) i z = V.height i z ^ 2 := by
  have h (b) := hV.causal i (Function.update ω i b) ω fun w hw => Function.update_of_ne hw.ne _ _
  have hp := hV.p_pos.ne'
  simp only [guess, (h _).2.1, (h _).2.2, Function.update_self]
  by_cases h : V.l ≤ V.x i ω z
  · simp only [h, ite_true, Bool.false_eq_true, ite_false]
    field_simp
    ring
  · simp only [h, ite_false]
    ring

end Valid

end Visit

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
