module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Observable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The spatial variation integral commutes with the tilted test
before any estimate on the distant insertion. Its absolute majorant
is used only to justify the change of order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Rigid.Special.Source.Insertion (point_le continuous_codim)
open Gap.Pressure (tilted)

variable {X : Observable}

def major (F : Frame) (a : Velocity) (ω : Point 2 → ℝ) (x : Point 2) :=
  (∑ i, |a.value x i| * (F.ρ⁻¹ * Gradient.size i * (amp F.ν F.t)⁻¹)) +
    |a.weight x| * (|3 - codim F.ν (F.t+ω x)| * (amp F.ν F.t)⁻¹)

theorem major_continuous (hν : IsFreeBoundaryState betaChi F.ν) (hω : Continuous ω)
    (a : Velocity) : Continuous (major F a ω) :=
  (continuous_finsetSum _ (fun i _ => (smooth_value a i).continuous.abs.mul continuous_const)).add
    ((weight_continuous a).abs.mul ((continuous_const.sub
      ((continuous_codim hν).comp (continuous_const.add hω))).abs.mul continuous_const))

theorem effect_le (hρ : 0 < F.ρ) (a : Velocity) (ω : Point 2 → ℝ) (x : Point 2)
    (σ : SpinConfiguration 2) : |effect F a ω x σ| ≤ major F a ω x := by
  simp only [effect,action,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,major]
  refine (abs_add_le ..).trans (add_le_add ((Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun i _ => ?_)) ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((derivative_control hρ i).2 x σ) (abs_nonneg _)
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (point_le hρ x σ) (abs_nonneg _)) (abs_nonneg _)

theorem mixed (h : Regular B D M f ω) (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (a : Velocity) (hX : IsBoundedObservable X) :
    Integrable (Function.uncurry (fun x σ => f x * effect F a ω x σ * X σ))
      (volume.prod F.ν.toMeasure) := by
  have hc := h.smooth.continuous
  have ho := h.optical.continuous
  have hi : Integrable (fun x => ‖f x‖ * major F a ω x) := (hc.norm.mul (major_continuous hν ho a)).integrable_of_hasCompactSupport
    h.compact.norm.mul_right
  have he := measurable_uncurry_of_continuous_of_measurable
    (u := effect F a ω) (effect_continuous hν hρ a ho) (fun x => (effect_bounded hρ a ω x).1)
  refine (hi.mul_prod (hX.integrable F.ν).norm).mono'
    (((hc.measurable.comp measurable_fst).mul he).mul
      (hX.1.comp measurable_snd)).aestronglyMeasurable ?_
  filter_upwards with p
  change ‖f p.1 * effect F a ω p.1 p.2 * X p.2‖ ≤ _
  rw [norm_mul,norm_mul,Real.norm_eq_abs (effect F a ω p.1 p.2)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (effect_le hρ a ω _ _) (norm_nonneg _)) (norm_nonneg _)

theorem average (h : Regular B D M f ω) (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (a : Velocity) (hX : IsBoundedObservable X) :
    Integrable (fun x => f x * F.mean f (effect F a ω x * X)) ∧
    F.mean f (F.field (variation F a f ω) * X) =
      ∫ x, f x * F.mean f (effect F a ω x * X) := by
  have hi := mixed h hν hρ a (X := X * F.weight f)
    (hX.mul (Frame.covered_weight hρ h.source.toCompactSource))
  have he := integral_integral_swap hi
  constructor
  · refine (hi.integral_prod_left.div_const (F.mass f)).congr ?_
    filter_upwards with x
    simp only [Function.uncurry,Frame.mass,Frame.mean,tilted,Pi.mul_apply,mul_assoc,
      integral_const_mul,mul_div_assoc]
  have hh (σ) := (field_variation h hν hρ a σ).2
  simp only [Frame.mean,tilted,Pi.mul_apply,mul_assoc,← mul_div_assoc,integral_div]
  apply congrArg (· / F.mass f)
  refine Eq.trans ?_ (he.symm.trans ?_)
  · simp only [integral_mul_const,← hh,Pi.mul_apply]
  simp only [Pi.mul_apply,mul_assoc,integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
