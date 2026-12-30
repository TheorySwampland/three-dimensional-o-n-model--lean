module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Area.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the spatial exponents once, then the
number of washing rounds and the loss in each round for the desired
moment order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Opening

variable {γ y v ε : ℝ} {M m t : ℕ}

def exponent (γ y : ℝ) := (γ-2)*y/200

structure Geometry (γ y v : ℝ) : Prop where
  lower : 2 < γ
  upper : γ < 3
  positive : 0 < y
  small : y ≤ 1/30
  width : 0 < v
  thin : v ≤ (γ-2)*y/20

theorem geometry (hγ : 2 < γ) (hγ' : γ < 3) {y₀ : ℝ} (h₀ : 0 < y₀) :
    ∃ y v : ℝ, y ≤ y₀ ∧ Geometry γ y v := by
  let y := min y₀ (1/30)
  have hy : 0 < y := lt_min h₀ (by norm_num)
  refine ⟨y,(γ-2)*y/20,min_le_left _ _,hγ,hγ',hy,min_le_right _ _,?_,le_rfl⟩
  exact div_pos (mul_pos (sub_pos.mpr hγ) hy) (by norm_num)

variable (g : Geometry γ y v)

include g in
theorem Geometry.bound : (γ-2)*y ≤ y :=
  mul_le_of_le_one_left g.positive.le (by linarith only [g.upper])

include g in
theorem Geometry.narrow : v ≤ y/10 := by
  linarith only [g.thin,g.bound,g.positive]

include g in
theorem Geometry.quarter : y ≤ 1/4 := by linarith only [g.small]

include g in
theorem Geometry.pos : 0 < exponent γ y :=
  div_pos (mul_pos (sub_pos.mpr g.lower) g.positive) (by norm_num)

include g in
theorem Geometry.le : exponent γ y ≤ 1/4 := by
  unfold exponent
  linarith only [g.bound,g.small]

structure Orders (γ y : ℝ) (M m : ℕ) (ε : ℝ) : Prop where
  order : 1 ≤ M
  loss : 0 < ε
  rounds : 4*(M:ℝ) ≤ (γ-2)*y/4*m
  total : 2*ε*m ≤ exponent γ y

include g in
theorem Geometry.orders (hM : 1 ≤ M) : ∃ (m : ℕ) (ε : ℝ), Orders γ y M m ε := by
  have hp : 0 < (γ-2)*y/4 := div_pos (mul_pos (sub_pos.mpr g.lower) g.positive) (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (4*(M:ℝ) / ((γ-2)*y/4))
  let t := exponent γ y
  have ht : 0 < t := g.pos
  let ε := t/(2*(1+(m:ℝ)))
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨m,ε,hM,he,?_,?_⟩
  · rw [mul_comm _ (m:ℝ)]
    exact (div_lt_iff₀ hp).mp hm |>.le
  have hx : ε * (2*(1+(m:ℝ))) = t := div_mul_cancel₀ _ (by positivity)
  change _ ≤ t
  linarith only [hx,he]

include g in
theorem Geometry.threshold (h : Orders γ y M m ε) (ht : t < m) :
    0 ≤ exponent γ y + 2*ε*(t:ℝ) ∧ exponent γ y + 2*ε*(t:ℝ) + ε ≤ y/10 := by
  have he := h.loss
  have hp := g.pos
  have htm : (t:ℝ) + 1 ≤ m := by exact_mod_cast ht
  have hx := mul_le_mul_of_nonneg_left htm (by positivity : 0 ≤ 2*ε)
  have hb := h.total
  refine ⟨by positivity,?_⟩
  unfold exponent at hb ⊢
  linarith only [hb,hx,g.bound,g.positive,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Opening
end
