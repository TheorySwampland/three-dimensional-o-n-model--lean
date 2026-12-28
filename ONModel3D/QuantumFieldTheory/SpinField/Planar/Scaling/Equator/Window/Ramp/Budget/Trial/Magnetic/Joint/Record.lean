module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Bad
import Mathlib.Tactic.Ring

/-! # Recovering both old channels from the spin-only posterior -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint

def output (p : Sample) : Output := (p.1.2,p.2)

def attach (σ : Channel.Field) (p : Output) : Sample := ((σ,p.1),p.2)

def blank (σ : Channel.Field) : Sample := attach σ (0,fun _ _ => false)

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample)

def ratio : ℝ := density ν X U J D A p / density ν X U J ∅ ∅ p

theorem ratio_pos : 0 < ratio ν X U J D A p := div_pos (density_pos ..) (density_pos ..)

theorem ratio_measurable : Measurable (ratio ν X U J D A) :=
  (measurable_density ..).div (measurable_density ..)

theorem continuous_ratio :
    Continuous fun σ : Channel.Field => ratio ν X U J D A ((σ,p.1.2),p.2) :=
  (continuous_density_at ν X U J D A p).div (continuous_density_at ν X U J ∅ ∅ p)
    (fun _ => (density_pos ..).ne')

theorem density_blank :
    density ν X U J ∅ ∅ p = density ν X U J ∅ ∅ (blank p.1.1) := by
  simp only [density,weight,White.weight,fill,White.fill,blank,attach,
    sum_empty,Real.exp_zero,factor,prod_empty]

theorem state_blank :
    state ν X U J ∅ ∅ p = state ν X U J ∅ ∅ (blank p.1.1) := by
  have hh : hidden ν X U J ∅ ∅ p = hidden ν X U J ∅ ∅ (blank p.1.1) := by
    apply Subtype.ext
    have he : posterior ν X U J ∅ ∅ p = posterior ν X U J ∅ ∅ (blank p.1.1) := by
      funext x
      rw [posterior,posterior,density_blank ν X U J p]
      simp only [weight,White.weight,fill,White.fill,blank,attach,sum_empty,Real.exp_zero,
        factor,prod_empty]
    simp only [hidden,he]
  rw [state,state,hh]
  rfl

theorem ratio_average {f : Channel.Field → ℝ} (hf : Continuous f) :
    ratio ν X U J D A p * (∫ σ, f σ ∂(state ν X U J D A p).toMeasure) =
      ∫ σ, f σ * likelihood X D A σ (output p) ∂(state ν X U J ∅ ∅ p).toMeasure := by
  have he : Continuous (fun σ => f σ * likelihood X D A σ (output p)) :=
    hf.mul (continuous_likelihood ..)
  rw [ratio,state_average ν X U J D A p hf.measurable,
    state_average ν X U J ∅ ∅ p he.measurable,div_mul_eq_mul_div,
    mul_div_cancel₀ _ (density_pos ..).ne']
  refine congrArg (· / _) (integral_congr_ae (.of_forall fun η => ?_))
  simp only [likelihood,gaussian,output,weight,White.weight,fill,White.fill,sum_empty,
    Real.exp_zero,factor,prod_empty]
  ring

theorem ratio_eq :
    ratio ν X U J D A p =
      ∫ σ, likelihood X D A σ (output p) ∂(state ν X U J ∅ ∅ p).toMeasure := by
  simpa only [integral_const,probReal_univ,one_smul,mul_one,one_mul] using
    ratio_average ν X U J D A p (continuous_const (y := (1:ℝ)))

theorem centered_one :
    centeredValue (state ν X U J ∅ ∅ (blank p.1.1)) X D A (output p) (fun _ => 1) =
      ratio ν X U J D A p - 1 := by
  rw [← state_blank ν X U J p]
  simp only [centeredValue,one_mul,ratio_eq ν X U J D A p,integral_const,probReal_univ,one_smul]

def innovation (j : Tag) (i : Fin 2) : ℝ :=
  ratio ν X U J D A p * prediction ν X U J D A p j i - prediction ν X U J ∅ ∅ p j i

theorem centered_trial (j : Tag) (i : Fin 2) :
    centeredValue (state ν X U J ∅ ∅ (blank p.1.1)) X D A (output p) (Signs.Tail.clipped j i) =
      innovation ν X U J D A p j i := by
  rw [← state_blank ν X U J p,centeredValue,← ratio_average ν X U J D A p
    (Signs.Tail.continuous_clipped j i)]
  rfl

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
