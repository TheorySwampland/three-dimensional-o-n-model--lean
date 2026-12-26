module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh.Cost
import Mathlib.Tactic

/-! Pulling a logarithmic moment estimate back through a dominated marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh

open MeasureTheory Finset
open Four.Stream
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ENNReal

open QuantumFieldTheory.SpinField.Critical.Charge

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ+}

structure Reading (μ : Measure Ω) (g : Ω → ℂ) (B : ℝ) : Prop where
  pos : ∀ᵐ x ∂μ, 0 < ‖g x‖
  log : Integrable (fun x => Real.log ‖g x‖ ^ 4) μ ∧
    (∫ x, Real.log ‖g x‖ ^ 4 ∂μ) ≤ B

theorem pull {A : Type} [MeasurableSpace A] {ν : Measure A} {g : Ω → A}
    {f : A → ℂ} {D L B : ℝ} (hg : Measurable g) (hm : Measurable f) (hd : 0 ≤ D)
    (h : μ.map g ≤ ENNReal.ofReal D • ν) (hp : ∀ᵐ y ∂ν, 0 < ‖f y‖)
    (hi : Integrable (fun y => Real.log ‖f y‖ ^ 4) ν)
    (hu : (∫ y, Real.log ‖f y‖ ^ 4 ∂ν) ≤ L) (hb : D * L ≤ B) :
    Reading μ (fun x => f (g x)) B := by
  have hq : QuasiMeasurePreserving g μ ν :=
    ⟨hg.aemeasurable, Measure.absolutelyContinuous_of_le_smul h⟩
  have hh := hi.smul_measure (c := ENNReal.ofReal D) ENNReal.ofReal_ne_top
  refine ⟨hq.ae hp, (hh.mono_measure h).comp_measurable hg, ?_⟩
  have hm' : Measurable fun y => Real.log ‖f y‖ ^ 4 := by fun_prop
  rw [← integral_map hg.aemeasurable hm'.aestronglyMeasurable]
  refine (integral_mono_measure h (ae_of_all _ fun y => ?_) hh).trans ?_
  · exact Even.pow_nonneg (by decide : Even 4) _
  rw [integral_smul_measure, ENNReal.toReal_ofReal hd, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hu hd).trans hb

theorem spin_reading {V E : Type} (G : Graph N V E) {g : Ω → Spin N}
    (hg : Measurable g) (h : μ.map g ≤ sphereLaw N) :
    Reading μ (fun x => coord G.a G.b (g x)) (cost N G.β) := by
  refine pull (D := 1) hg (continuous_coord _ _).measurable zero_le_one
    (by simpa using h) ?_ (integrable_coord G.axes) (coord_le G.a G.b) ?_
  · exact (ae_coord_ne_zero G.axes.ab).mono fun _ hy => norm_pos_iff.mpr hy
  rw [one_mul, cost]
  exact le_add_of_nonneg_right (mul_pos (scale_pos _) (Buffer.logMoment_pos G.pos _)).le

theorem center_reading (N : ℕ+) {β : ℝ} (hβ : 0 < β) {g : Ω → ℂ}
    (hg : Measurable g) (h : μ.map g ≤ ENNReal.ofReal (scale β) • Normal.gauss β 0) :
    Reading μ g (cost N β) :=
  pull (g := g) (f := id) hg measurable_id (scale_pos _).le h (gaussian_pos hβ) (gaussian_log hβ).1
    (gaussian_log hβ).2 (le_add_of_nonneg_left (sphereCost_nonneg N))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh
end
