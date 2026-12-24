module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Moment
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The partition function and the marked function of one colour as functions of
the amplitude at one site, relative to their environment,
continuity/scalar-variance/transport.md, section 1, at zero field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open Filter MeasureTheory Function
open Color
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Directional (adjacent)
open scoped Topology

variable {β : ℝ} {a : Site → ℝ} {x y : Site} {t u : ℝ}

/-- The ratio of the partition functions with amplitude t and with amplitude a x at x. -/
def tilt (β : ℝ) (a : Site → ℝ) (x : Site) (t : ℝ) : ℝ :=
  ∫ ω, Real.exp ((t - a x) * torque β 0 a x ω) ∂(Frozen.law β 0 a).toMeasure

/-- The marked function with amplitude t at x, relative to the partition function
of the environment. -/
def climb (β : ℝ) (a : Site → ℝ) (x : Site) (t : ℝ) : ℝ :=
  ∫ ω, sign (ω x) * Real.exp ((t - a x) * torque β 0 a x ω) ∂(Frozen.law β 0 a).toMeasure

/-- The sum of the conditional means at the neighbours, multiplied by β. -/
def pressure (β : ℝ) (a : Site → ℝ) (x : Site) : ℝ := β * ∑ y ∈ adjacent x, height β 0 a y

theorem continuous_weight (β : ℝ) (a : Site → ℝ) (x : Site) (r : ℝ) :
    Continuous fun ω => Real.exp (r * torque β 0 a x ω) :=
  (continuous_const.mul (continuous_torque β 0 a x)).rexp

theorem tilt_pos (β : ℝ) (a : Site → ℝ) (x : Site) (t : ℝ) : 0 < tilt β a x t :=
  integral_exp_pos (integrable_law β 0 a (continuous_weight β a x _))

theorem tilt_self (β : ℝ) (a : Site → ℝ) (x : Site) : tilt β a x (a x) = 1 := by
  simp [tilt]

theorem climb_self (β : ℝ) (a : Site → ℝ) (x : Site) : climb β a x (a x) = magnet β 0 a x := by
  simp [climb, magnet]

/-- The ratios of partition functions form a cocycle. -/
theorem tilt_update (hβ : 0 ≤ β) (ha : ∀ y, 0 ≤ a y) (x : Site) (ht : 0 ≤ t) (u : ℝ) :
    tilt β (update a x t) x u * tilt β a x t = tilt β a x u := by
  have h := integral_update hβ ha 0 x ht (continuous_weight β a x (u - t))
  rw [tilt, update_self, torque_update, h]
  change _ / tilt β a x t * tilt β a x t = _
  rw [div_mul_cancel₀ _ (tilt_pos β a x t).ne', tilt]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [← Real.exp_add]
  exact congrArg Real.exp (by ring)

theorem climb_eq (hβ : 0 ≤ β) (ha : ∀ y, 0 ≤ a y) (x : Site) (ht : 0 ≤ t) :
    climb β a x t = tilt β a x t * magnet β 0 (update a x t) x := by
  have h := integral_update hβ ha 0 x ht (Frozen.continuous_sign x)
  rw [magnet, h, climb]
  exact (mul_div_cancel₀ _ (tilt_pos β a x t).ne').symm

theorem climb_zero (hβ : 0 ≤ β) (ha : ∀ y, 0 ≤ a y) (x : Site) : climb β a x 0 = 0 := by
  rw [climb_eq hβ ha x le_rfl, magnet_zero hβ (update_nonneg ha le_rfl) 0 (update_self _ _ _),
    mul_zero]

theorem sign_mul_torque (β : ℝ) (a : Site → ℝ) (x : Site) (ω : Site → Bool) :
    sign (ω x) * torque β 0 a x ω = β * ∑ z ∈ adjacent x, a z * sign (ω z) := by
  rw [torque, ← mul_assoc, ← sq, sign_sq, one_mul, zero_add]

/-- The derivative of the marked function in the amplitude. -/
theorem hasDerivAt_climb (hβ : 0 ≤ β) (ha : ∀ y, 0 ≤ a y) (x : Site) (ht : 0 ≤ t) :
    HasDerivAt (climb β a x) (tilt β a x t * pressure β (update a x t) x) t := by
  have hc := continuous_torque β 0 a x
  have h1 := PhaseDiagram.Infrared.hasDerivAt_integral_compact (μ := (Frozen.law β 0 a).toMeasure)
    (fun t ω => sign (ω x) * Real.exp ((t - a x) * torque β 0 a x ω))
    (fun t ω => sign (ω x) * (Real.exp ((t - a x) * torque β 0 a x ω) * torque β 0 a x ω))
    (fun t => (Frozen.continuous_sign x).mul (continuous_weight β a x _))
    (((Frozen.continuous_sign x).comp continuous_snd).mul ((((continuous_fst.sub
      continuous_const).mul (hc.comp continuous_snd)).rexp).mul (hc.comp continuous_snd)))
    (fun t ω => by
      have h2 := (((hasDerivAt_id' t).sub_const (a x)).mul_const (torque β 0 a x ω)).exp
      rw [one_mul] at h2
      exact h2.const_mul _) t
  refine h1.congr_deriv ?_
  have hz (z : Site) (hz : z ∈ adjacent x) : tilt β a x t * height β 0 (update a x t) z =
      ∫ ω, a z * (sign (ω z) * Real.exp ((t - a x) * torque β 0 a x ω))
        ∂(Frozen.law β 0 a).toMeasure := by
    have hn : z ≠ x := by
      rintro rfl
      exact Directional.not_adjacent _ hz
    have h := integral_update hβ ha 0 x ht (Frozen.continuous_sign z)
    rw [height, update_of_ne hn, magnet, h, integral_const_mul]
    change _ * (_ * (_ / tilt β a x t)) = _
    have := (tilt_pos β a x t).ne'
    field_simp
  have hi (z : Site) : Integrable (fun ω => a z * (sign (ω z) *
      Real.exp ((t - a x) * torque β 0 a x ω))) (Frozen.law β 0 a).toMeasure :=
    integrable_law β 0 a (continuous_const.mul
      ((Frozen.continuous_sign z).mul (continuous_weight β a x _)))
  rw [pressure, mul_left_comm, Finset.mul_sum, Finset.sum_congr rfl hz,
    ← integral_finsetSum _ fun z _ => hi z, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [mul_left_comm, sign_mul_torque, mul_left_comm, Finset.mul_sum]
  exact congrArg (β * ·) (Finset.sum_congr rfl fun z _ => by ring)

theorem continuous_climb (β : ℝ) (a : Site → ℝ) (x : Site) : Continuous (climb β a x) := by
  have h : Continuous fun p : ℝ × (Site → Bool) =>
      sign (p.2 x) * Real.exp ((p.1 - a x) * torque β 0 a x p.2) :=
    ((Frozen.continuous_sign x).comp continuous_snd).mul (((continuous_fst.sub
      continuous_const).mul ((continuous_torque β 0 a x).comp continuous_snd)).rexp)
  have := continuous_parametric_integral_of_continuous (μ := (Frozen.law β 0 a).toMeasure)
    (s := Set.univ) (f := fun t ω => sign (ω x) * Real.exp ((t - a x) * torque β 0 a x ω))
    h isCompact_univ
  rw [Measure.restrict_univ] at this
  exact this

theorem pressure_nonneg (hβ : 0 ≤ β) (ha : ∀ y, 0 ≤ a y) (x : Site) : 0 ≤ pressure β a x :=
  mul_nonneg hβ (Finset.sum_nonneg fun y _ => height_nonneg hβ le_rfl ha y)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
