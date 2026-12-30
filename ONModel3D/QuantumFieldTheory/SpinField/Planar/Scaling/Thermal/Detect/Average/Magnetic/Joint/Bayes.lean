module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Bayes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Weight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The likelihood ratio and variation bound for a joint thermal report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint
open Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample)

variable (β) in
def ratio : ℝ := density β ν X U J D A p / density β ν X U J ∅ ∅ p

theorem ratio_pos : 0 < ratio β ν X U J D A p := div_pos (density_pos ..) (density_pos ..)

theorem ratio_measurable : Measurable (ratio β ν X U J D A) :=
  (measurable_density ..).div (measurable_density ..)

theorem continuous_ratio :
    Continuous fun σ : Channel.Field => ratio β ν X U J D A ((σ,p.1.2),p.2) :=
  (continuous_density_at ν X U J D A p).div (continuous_density_at ν X U J ∅ ∅ p)
    (fun _ => (density_pos ..).ne')

theorem density_blank :
    density β ν X U J ∅ ∅ p = density β ν X U J ∅ ∅ (blank p.1.1) := by
  simp only [density,weight,White.weight,fill,White.fill,blank,Joint.attach,
    sum_empty,Real.exp_zero,factor,prod_empty]

theorem state_blank :
    state β ν X U J ∅ ∅ p = state β ν X U J ∅ ∅ (blank p.1.1) := by
  have hh : hidden β ν X U J ∅ ∅ p = hidden β ν X U J ∅ ∅ (blank p.1.1) := by
    apply Subtype.ext
    have he : posterior β ν X U J ∅ ∅ p = posterior β ν X U J ∅ ∅ (blank p.1.1) := by
      funext x
      rw [posterior,posterior,density_blank ν X U J p]
      simp only [weight,White.weight,fill,White.fill,blank,Joint.attach,sum_empty,Real.exp_zero,
        factor,prod_empty]
    simp only [hidden,he]
  rw [state,state,hh]
  rfl

theorem ratio_average {f : Channel.Field → ℝ} (hf : Continuous f) :
    ratio β ν X U J D A p * (∫ σ, f σ ∂(state β ν X U J D A p).toMeasure) =
      ∫ σ, f σ * Joint.likelihood X D A σ (output p) ∂(state β ν X U J ∅ ∅ p).toMeasure := by
  have he : Continuous (fun σ => f σ * Joint.likelihood X D A σ (output p)) :=
    hf.mul (continuous_likelihood ..)
  rw [ratio,state_average ν X U J D A p hf.measurable,
    state_average ν X U J ∅ ∅ p he.measurable,div_mul_eq_mul_div,
    mul_div_cancel₀ _ (density_pos ..).ne']
  refine congrArg (· / _) (integral_congr_ae (.of_forall fun η => ?_))
  simp only [Joint.likelihood,Joint.gaussian,output,weight,White.weight,fill,White.fill,sum_empty,
    Real.exp_zero,factor,prod_empty]
  ring

theorem ratio_eq :
    ratio β ν X U J D A p =
      ∫ σ, Joint.likelihood X D A σ (output p) ∂(state β ν X U J ∅ ∅ p).toMeasure := by
  simpa only [integral_const,probReal_univ,one_smul,mul_one,one_mul] using
    ratio_average (β := β) ν X U J D A p (continuous_const (y := (1:ℝ)))

theorem centered_one :
    centeredValue (state β ν X U J ∅ ∅ (blank p.1.1)) X D A (output p) (fun _ => 1) =
      ratio β ν X U J D A p - 1 := by
  rw [← state_blank ν X U J p]
  simp only [centeredValue,one_mul,ratio_eq ν X U J D A p,integral_const,probReal_univ,one_smul]

variable (β) in
def innovation (j : Tag) (i : Fin 2) : ℝ :=
  ratio β ν X U J D A p * prediction β ν X U J D A p j i - prediction β ν X U J ∅ ∅ p j i

theorem centered_trial (j : Tag) (i : Fin 2) :
    centeredValue (state β ν X U J ∅ ∅ (blank p.1.1)) X D A (output p) (Signs.Tail.clipped j i) =
      innovation β ν X U J D A p j i := by
  rw [← state_blank ν X U J p,centeredValue,← ratio_average ν X U J D A p
    (Signs.Tail.continuous_clipped j i)]
  rfl

end Joint

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint
open Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample)

theorem ratio_next (Q : Finset Site) (x : Pattern 2 Q) :
    ratio β ν X U J D A p * nextDensity β ν X U J D A p Q x =
      nextDensity β ν X U J ∅ ∅ p Q x * ratio β ν X U (J ∪ Q) D A (fill Q (p,x)) := by
  unfold ratio nextDensity
  rw [div_mul_eq_mul_div,mul_div_cancel₀ _ (density_pos ..).ne',
    div_mul_eq_mul_div,mul_div_cancel₀ _ (density_pos ..).ne']

theorem continuous_ratio_next (Q : Finset Site) :
    Continuous fun x => ratio β ν X U (J ∪ Q) D A (fill Q (p,x)) :=
  (continuous_ratio ν X U (J ∪ Q) D A p).comp (continuous_fill Q p.1.1)

theorem ratio_wall {Q : Finset Site} (hq : Q ⊆ U \ J) :
    (∫ x, ratio β ν X U (J ∪ Q) D A (fill Q (p,x))
      ∂reading β ν X U J ∅ ∅ p Q) = ratio β ν X U J D A p := by
  rw [integral_reading_density ν X ∅ ∅ p hq]
  simp_rw [← ratio_next ν X U J D A p Q]
  rw [integral_const_mul,nextDensity_mass ν X U J D A p hq,mul_one]

variable (Q : Finset Site)

variable (β) in
def deviation : ℝ :=
  ∫ x, |ratio β ν X U (J ∪ Q) D A (fill Q (p,x)) - 1| ∂reading β ν X U J ∅ ∅ p Q

variable {U J Q}

theorem ratio_sub_one_le (hq : Q ⊆ U \ J) :
    |ratio β ν X U J D A p - 1| ≤ deviation β ν X U J D A p Q := by
  have hi : Integrable (fun x => ratio β ν X U (J ∪ Q) D A (fill Q (p,x)))
      (reading β ν X U J ∅ ∅ p Q) :=
    (continuous_ratio_next ..).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := abs_integral_le_integral_abs (μ := reading β ν X U J ∅ ∅ p Q)
    (f := fun x => ratio β ν X U (J ∪ Q) D A (fill Q (p,x)) - 1)
  rw [integral_sub hi (integrable_const _),ratio_wall ν X U J D A p hq,
    integral_const,probReal_univ,one_smul] at h
  exact h

theorem variation_eq (hq : Q ⊆ U \ J) :
    ratio β ν X U J D A p *
      (∫ x, |nextDensity β ν X U J D A p Q x - nextDensity β ν X U J ∅ ∅ p Q x| ∂reference 2 Q) =
    ∫ x, |ratio β ν X U (J ∪ Q) D A (fill Q (p,x)) - ratio β ν X U J D A p|
      ∂reading β ν X U J ∅ ∅ p Q := by
  rw [← integral_const_mul,integral_reading_density ν X ∅ ∅ p hq]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← abs_of_pos (ratio_pos ν X U J D A p), ← abs_mul,
    abs_of_pos (ratio_pos ..), mul_sub,ratio_next]
  rw [← abs_of_pos (nextDensity_pos ν X U J ∅ ∅ p Q x), ← abs_mul,
    abs_of_pos (nextDensity_pos ..), mul_sub,mul_comm (ratio β ν X U J D A p)]

theorem weighted_variation_le (hq : Q ⊆ U \ J) :
    ratio β ν X U J D A p *
      (∫ x, |nextDensity β ν X U J D A p Q x - nextDensity β ν X U J ∅ ∅ p Q x| ∂reference 2 Q) ≤
      2 * deviation β ν X U J D A p Q := by
  rw [variation_eq ν X D A p hq]
  let f := fun x => ratio β ν X U (J ∪ Q) D A (fill Q (p,x))
  let L := ratio β ν X U J D A p
  let μ := reading β ν X U J ∅ ∅ p Q
  have hc : Continuous f := continuous_ratio_next ..
  have hi : Integrable (fun x => |f x - 1|) μ :=
    (hc.sub continuous_const).abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ ≤ ∫ x, (|f x - 1| + |L - 1|) ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        (hi.add (integrable_const _))
      exact ae_of_all _ fun x => by
        change |f x - L| ≤ |f x - 1| + |L - 1|
        rw [abs_sub_comm L 1]
        exact abs_sub_le (f x) 1 L
    _ = deviation β ν X U J D A p Q + |L - 1| := by
      rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]
      rfl
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add le_rfl (ratio_sub_one_le ν X D A p hq)

theorem variation_le (hq : Q ⊆ U \ J) (he : deviation β ν X U J D A p Q ≤ 1 / 2) :
    (∫ x, |nextDensity β ν X U J D A p Q x - nextDensity β ν X U J ∅ ∅ p Q x| ∂reference 2 Q) ≤
      4 * deviation β ν X U J D A p Q := by
  have hl : 1 / 2 ≤ ratio β ν X U J D A p := by
    linarith [(abs_le.mp ((ratio_sub_one_le ν X D A p hq).trans he)).1]
  have hv := (mul_le_mul_of_nonneg_right hl (integral_nonneg fun _ => abs_nonneg _)).trans
    (weighted_variation_le ν X D A p hq)
  linarith

end Joint

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic
end
