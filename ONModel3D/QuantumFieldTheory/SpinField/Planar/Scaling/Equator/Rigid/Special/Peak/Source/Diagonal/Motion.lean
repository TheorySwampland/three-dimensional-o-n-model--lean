module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Exchange
import Mathlib.Tactic.Ring

/-! Fubini for a fixed smooth diagonal probe. The velocity may cross
the pole of the chart. Its singularity is integrable after centering
the spherical majorant at the moving parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open Motion
open scoped Topology

open Equator.Quiet.Sphere renaming weight → density, weight_pos → density_pos

abbrev Positions := (ℝ × Point 2) × Point 2

def travel : Measure Positions := (duration.prod volume).prod volume

def stimulus (n : ℝ) (q : Point 2) := Cap.window n q * (4 * √(quadratic q))

def pulse (n : ℝ) (v : Positions) := speedTest n 0 v.1.2 v.2 v.1.1

theorem pulse_measurable (n : ℝ) : Measurable (pulse n) := by
  have hp : Measurable (fun v : Positions => ((v.1.2, v.2), v.1.1, (0 : ℝ))) :=
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_const)
  change Measurable (speedAt n ∘ (fun v : Positions => ((v.1.2, v.2), v.1.1, (0 : ℝ))))
  exact (speed_measurable n).comp hp

theorem stimulus_integrable (n : ℝ) : Integrable (stimulus n) := by
  have hq : Continuous quadratic := smooth_radius.continuous.div_const 4
  exact ((Cap.window_smooth n).continuous.mul (continuous_const.mul hq.sqrt)).integrable_of_hasCompactSupport
    (Cap.window_compact n).mul_right

theorem pulse_integrable (n : ℝ) :
    Integrable (fun v => pulse n v * density 3 v.2) travel := by
  let p (x : ℝ × Point 2) := x.1 • x.2
  have hp : Measurable p := measurable_fst.smul measurable_snd
  have hi := fiber_integrable ((stimulus_integrable n).comp_snd duration) hp
    (measurable_const.add Cap.opposite_measurable) first_integrable
  have hm : Measurable (fun v : Positions => pulse n v * density 3 v.2) :=
    (pulse_measurable n).mul ((smooth_weight 3).continuous.measurable.comp measurable_snd)
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [chord_range_ae hp] with v hv
  have hh := velocity_bound (ρ := 0) le_rfl
    (show chord (v.1.1 • v.1.2) v.2 < 4 from hv.2)
  dsimp only [pulse, speedTest, fiberCost, stimulus, p, Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Cap.window_range _ _).1,
    abs_of_pos (density_pos 3 v.2)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Cap.window_range _ _).1)
    (density_pos _ _).le).trans_eq (by ring)

theorem speed_ae (n : ℝ) :
    ∀ᵐ z ∂volume, ∀ᵐ u ∂duration, Integrable (fun p => speedTest n 0 p z u) := by
  have hi : Integrable (fun v : Positions => pulse n v * density 3 v.2)
      ((duration.prod volume).prod volume) := pulse_integrable n
  filter_upwards [hi.prod_left_ae] with z hz
  filter_upwards [hz.prod_right_ae] with u hu
  refine (hu.mul_const (density 3 z)⁻¹).congr (.of_forall fun p => ?_)
  simp only [pulse, mul_inv_cancel_right₀ (density_pos 3 z).ne']

variable {K : Kernel} {m : Point 2 → ℝ} {F : PairField} {d T ε C n h : ℝ}

def testedPulse (K : Kernel) (m : Point 2 → ℝ) (ε n h : ℝ) (v : Positions) :=
  pulse n v * tested K m ε h v.1.2 v.2

theorem Representation.tested_integrable (r : Representation F d T ε C K m)
    (B : ProbeBound n h) :
    Integrable (testedPulse K m ε n h) ((duration.prod volume).prod volume) := by
  obtain ⟨L, hL, he⟩ := r.tested_price B
  have hp : Measurable (fun v : Positions => (v.1.2, v.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hm : Measurable (testedPulse K m ε n h) := by
    unfold testedPulse
    have ht := (tested_measurable r.measured r.measured_mass ε h).comp hp
    exact (pulse_measurable n).mul ht
  refine ((pulse_integrable n).abs.mul_const L).mono' hm.aestronglyMeasurable
    (.of_forall fun v => ?_)
  dsimp only [testedPulse]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (density_pos 3 v.2), mul_assoc]
  by_cases hw : Cap.window n v.1.2 = 0
  · simp only [pulse, speedTest, hw, zero_mul, abs_zero]
    exact le_rfl
  exact mul_le_mul_of_nonneg_left (he v.1.2 hw v.2) (abs_nonneg _)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal
end
