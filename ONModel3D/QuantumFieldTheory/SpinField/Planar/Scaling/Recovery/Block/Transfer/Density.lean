module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Deletion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Observation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Quarter.Density
import ONModel3D.StatisticalMechanics.CenterPlane.PinOrder

/-! A bound on nonnegative local observables controls every value of the
finite spin density and survives multiplication by the observation likelihood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Window
open Ramp Ramp.Budget.Trial
open Ramp.Budget.Trial.Relay.Collar (Dominates)
open scoped ENNReal

variable {ν μ : Channel.State} {U V J W P : Finset Site} {M : ℝ}
    {D : Finset White.Tag} {A : Finset Magnetic.Tag}

theorem actual_le (hν : ResamplesWindow betaChi U ν) (hμ : ResamplesWindow betaChi U μ)
    (hv : U ⊆ V) (h : Dominates ν μ V M) (σ : Channel.Field) :
    Budget.actual ν U σ ≤ M * Budget.actual μ U σ := by
  have : (reference 2 U).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure (fun _ : ↥U => sphereLaw 2)
  refine CenterPlane.le_of_density_tests (reference 2 U)
    (windowDensity 2 U (betaChi,ν)).continuous
    ((continuous_const (y := M)).mul (windowDensity 2 U (betaChi,μ)).continuous)
    ?_ (LayerBridge.Exterior.read U σ)
  intro F hF
  have hh := h (observe F) (observe F).continuous (fun _ => hF _) (Quarter.observe_depends hv F)
  rw [integral_windowDensity hν,integral_windowDensity hμ] at hh
  rw [← integral_const_mul] at hh
  exact hh.trans_eq (integral_congr_ae (ae_of_all _ fun x => mul_left_comm M (F x) _))

theorem weight_le (hν : ResamplesWindow betaChi U ν) (hμ : ResamplesWindow betaChi U μ)
    (hv : U ⊆ V) (h : Dominates ν μ V M) (X : ℝ) (D : Finset White.Tag) (A : Finset Magnetic.Tag)
    (p : Magnetic.Sample) :
    Magnetic.weight ν X U D A p ≤ M * Magnetic.weight μ X U D A p := by
  unfold Magnetic.weight White.weight
  rw [← mul_assoc M,← mul_assoc M]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (actual_le hν hμ hv h p.1.1) (Real.exp_pos _).le)
    (Magnetic.factor_pos ..).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer
end
