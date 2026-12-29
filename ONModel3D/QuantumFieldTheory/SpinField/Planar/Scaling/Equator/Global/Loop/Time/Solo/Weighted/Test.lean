module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Definition
import Mathlib.Tactic.Linarith

/-! Parameter measurability and uniform angular bounds for the
five weights in a single shoulder reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

section

variable {Ω : Type*} [MeasurableSpace Ω] {p ε β θ : Ω → ℝ}

theorem q_measurable (hp : Measurable p) (he : Measurable ε) (hθ : Measurable θ) :
    Measurable (fun x => q (p x) (ε x) (θ x)) :=
  ((hθ.div he).pow hp).min measurable_const

theorem cap_measurable (hp : Measurable p) (he : Measurable ε) (hθ : Measurable θ) :
    Measurable (fun x => cap (p x) (ε x) (θ x)) :=
  (q_measurable hp he hθ).min (he.div hθ)

theorem far_measurable (hb : Measurable β) (hθ : Measurable θ) :
    Measurable (fun x => far (β x) (θ x)) :=
  Measurable.ite (measurableSet_le (hb.div_const 64) hθ) (hb.div hθ) measurable_const

theorem near_measurable (hb : Measurable β) (hθ : Measurable θ) :
    Measurable (fun x => near (β x) (θ x)) :=
  Measurable.ite (measurableSet_le hθ (hb.div_const 2)) (hθ.pow_const _) measurable_const

theorem retain_measurable (hb : Measurable β) (hθ : Measurable θ) :
    Measurable (fun x => retain (β x) (θ x)) :=
  Measurable.ite (measurableSet_lt (hb.div_const 2) hθ) measurable_const measurable_const

end

variable {β ε θ : ℝ}

theorem q_bound (p : ℝ) (he : 0 < ε) (hθ : θ ∈ Ioo 0 (π/2)) : |q p ε θ| ≤ 1 := by
  have hp := Real.rpow_nonneg (div_nonneg hθ.1.le he.le) p
  rw [q,abs_of_nonneg (le_min hp zero_le_one)]
  exact min_le_right _ _

theorem cap_bound (p : ℝ) (he : 0 < ε) (hθ : θ ∈ Ioo 0 (π/2)) : |cap p ε θ| ≤ 1 := by
  have hn : 0 ≤ q p ε θ := le_min (rpow_nonneg (div_nonneg hθ.1.le he.le) p) zero_le_one
  rw [cap,abs_of_nonneg (le_min hn (div_nonneg he.le hθ.1.le))]
  exact (min_le_left _ _).trans (min_le_right _ _)

theorem far_bound (hb : β ∈ Ioc (0:ℝ) 1) (hθ : θ ∈ Ioo 0 (π/2)) : |far β θ| ≤ 64 := by
  rw [far]
  split
  next h =>
    rw [abs_of_pos (div_pos hb.1 hθ.1),div_le_iff₀ hθ.1]
    linarith only [h]
  norm_num

theorem near_bound (hb : β ∈ Ioc (0:ℝ) 1) (hθ : θ ∈ Ioo 0 (π/2)) : |near β θ| ≤ 1 := by
  rw [near]
  split
  next h =>
    rw [abs_of_nonneg (rpow_nonneg hθ.1.le _)]
    exact rpow_le_one hθ.1.le (by linarith only [h,hb.2]) (by norm_num)
  norm_num

theorem retain_bound (_hb : β ∈ Ioc (0:ℝ) 1) (_hθ : θ ∈ Ioo 0 (π/2)) :
    |retain β θ| ≤ 1 := by
  rw [retain]
  split <;> norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo
end
