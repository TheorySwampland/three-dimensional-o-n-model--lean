module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Experiment.Slice
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Mark.Reading
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Prediction

/-! At a fixed time one field and one choice of exceptional sites work for
all noise scales. The final prediction error uses the same heat loss as
each scale increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Experiment

open MeasureTheory Set Passage
open Heat (truncated regular_truncated)
open Transport (point energy)
open Coordinate (Gradient encode)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J s₀ y : E → ℝ} {d : V → ℝ} {D t b h Y CL L K M s σ : ℝ} {R : ℕ}
  {π : Measure ((V → ℝ) × (V → ℝ))} {g : (V → ℝ) → V → ℝ}
local notation "X" => (V → ℝ)

variable (a : Setting u v J s₀ d D t b h Y π y CL L K M s R)

def sites (g : X → X) : X → Finset V :=
  Mark.mask (regular_truncated a.cut).toSmooth h s g

def slope (g : X → X) (w : X) : X :=
  Amplify.G u v J y b d (sites a g w) w

def reading (g : X → X) : ℝ → ℝ :=
  Replica.pairing (π.map (point s)) (slope a g) (Coordinate.field b d g ∘ encode b d)

variable (hg : Gradient π (truncated h) s (2 * h) g)

include hg

theorem measurable_sites : Measurable (sites a g) :=
  Mark.measurable_mask _ _ _ hg.lipschitz.choose_spec.continuous.measurable

theorem count_le : (∫ w, ((sites a g w).card : ℝ) ∂π.map (point s)) ≤ Y :=
  (Mark.integral_card (regular_truncated a.cut).toSmooth h hg.toExtendsSpeed).le.trans a.count

theorem integrable_slope (i : V) :
    Integrable (fun w => slope a g w i) (π.map (point s)) := by
  have := a.toReady.prob
  exact Mark.integrable_G a.net y (width_pos a) (a.entropy s (interior_time a)).2.1
    (measurable_sites a hg) i

theorem work_eq :
    work u v J y d b h π s = ∫ w, ∑ i, slope a g w i *
      (Coordinate.field b d g ∘ encode b d) w i ∂π.map (point s) :=
  (Mark.integral_via a.net y h (regular_truncated a.cut) hg (width_pos a) a.box.pos
    (plus_density a) (minus_density a) (Ioo_subset_Icc_self (interior_time a)) a.opt.toIsPlan).symm

theorem reading_nonneg (σ : ℝ) : 0 ≤ reading a g σ :=
  Mark.pairing_nonneg a.net y h (regular_truncated a.cut) hg (width_pos a) a.box.pos
    (plus_density a) (minus_density a) (Ioo_subset_Icc_self (interior_time a)) a.opt.toIsPlan
    a.order σ

include a

theorem work_nonneg : 0 ≤ work u v J y d b h π s :=
  Mark.via_nonneg a.net y h (regular_truncated a.cut) hg (width_pos a) a.box.pos
    (plus_density a) (minus_density a) (Ioo_subset_Icc_self (interior_time a))
    a.opt.toIsPlan a.order

theorem velocity_nonneg :
    ∀ᵐ w ∂π.map (point s), 0 ≤ (Coordinate.field b d g ∘ encode b d) w :=
  Mark.ae_velocity_nonneg (regular_truncated a.cut) hg (width_pos a) a.box.pos
    (plus_density a) (minus_density a) (Ioo_subset_Icc_self (interior_time a))
    a.opt.toIsPlan a.order

omit hg in
theorem slope_nonneg (g : X → X) :
    ∀ᵐ w ∂π.map (point s), 0 ≤ slope a g w :=
  Mark.ae_G_nonneg a.net y (width_pos a) (a.entropy s (interior_time a)).2.1 (sites a g)

theorem fine (σ ρ : ℝ) (hσ : 0 < σ) (hρ : 0 < ρ) :
    work u v J y d b h π s - reading a g σ ≤
      K / b * (ρ * Fintype.card V + ρ⁻¹ * loss π d b h s σ) +
      4 * h / b * (price u v J y d L π s + L * Y +
        Real.exp (Angular.price D 3) * Fintype.card V * Real.exp (-K)) := by
  have := a.toReady.prob
  have hb := width_pos a
  have hH := (regular_truncated a.cut).nonneg_bound
  have hm := Mark.measurable_velocity hg hb a.box.pos hH
  have hf := Amplify.fine a.net a.box y hb L (a.entropy s (interior_time a)).2.1
    (zero_le_one.trans a.level) hρ a.cut.le (measurable_sites a hg) hm
    (Mark.velocity_bound hg hb a.box.pos) hσ
  rw [Heat.predictionLoss_field hg hb a.box.pos hH (plus_density a) (minus_density a)
    (Ioo_subset_Icc_self (interior_time a)) a.opt.toIsPlan hσ] at hf
  rw [work_eq a hg]
  exact (le_abs_self _).trans (hf.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (count_le a hg) a.penalty)) le_rfl)
      (div_nonneg (mul_nonneg (by norm_num) a.cut.le) hb.le))))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Experiment
end
