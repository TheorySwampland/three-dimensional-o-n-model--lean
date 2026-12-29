module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Damping
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Energy
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! Fubini on the regularized pair recovers the product of the two
positive-frequency windows with one heat factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading

open MeasureTheory QFTInfra.Foundation
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open Boost (Event wave)
open Turn (origin)
open scoped ComplexConjugate

def source (f : Event → ℝ) (z : EnergyPoint) (p : Event) : ℂ :=
  (f p : ℂ) * wave (origin p z)

def read (f : Event → ℝ) (z : EnergyPoint) := ∫ p, source f z p

def pair (ε : ℝ) (f g : Event → ℝ) (p : Event × Event) (z : EnergyPoint) : ℂ :=
  (heat ε z : ℂ) * (conj (source f z p.1) * source g z p.2)

variable {P : Point 2 → ℝ} {σ : Measure EnergyPoint} {ε : ℝ} {f g : Event → ℝ}

theorem norm_source (f : Event → ℝ) (z : EnergyPoint) (p : Event) :
    ‖source f z p‖ = ‖f p‖ := by
  rw [source,norm_mul,Boost.unit,mul_one,Complex.norm_real]

theorem read_bound (hf : Integrable f) : ∃ B, ∀ z, ‖read f z‖ ≤ B :=
  ⟨_,fun z => norm_integral_le_of_norm_le hf.norm (.of_forall fun p => (norm_source f z p).le)⟩

theorem read_continuous (hf : Continuous f) (hc : HasCompactSupport f) : Continuous (read f) := by
  refine continuous_of_dominated (F := source f) ?_
    (fun z => .of_forall fun p => (norm_source f z p).le)
    (hf.integrable_of_hasCompactSupport hc).norm ?_
  · intro z
    apply Continuous.aestronglyMeasurable
    unfold source Boost.wave origin
    fun_prop
  · refine .of_forall fun p => ?_
    unfold source Boost.wave origin
    fun_prop

theorem regularized (h : Law P σ) (he : 0 < ε)
    (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g) :
    (∫ p : Event × Event, ∫ z, pair ε f g p z ∂σ) =
      ∫ z, (heat ε z : ℂ) * (conj (read f z) * read g z) ∂σ := by
  have := h.locallyFinite
  have hi : Integrable (Function.uncurry (pair ε f g)) (volume.prod σ) := by
    have hu : Integrable (fun p : Event × Event => ‖f p.1‖ * ‖g p.2‖) := by
      rw [Measure.volume_eq_prod]
      exact (hf.integrable_of_hasCompactSupport hfc).norm.mul_prod
        (hg.integrable_of_hasCompactSupport hgc).norm
    refine (hu.mul_prod (h.integrable he)).mono' ?_ (.of_forall fun p => ?_)
    · apply Continuous.aestronglyMeasurable
      unfold Function.uncurry pair source heat Boost.wave origin
      fun_prop
    · dsimp only [Function.uncurry,pair]
      rw [norm_mul,Complex.norm_real,heat,Real.norm_of_nonneg (Real.exp_pos _).le,norm_mul,
        Complex.norm_conj,norm_source,norm_source,mul_comm]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only [pair,read]
  rw [integral_const_mul,Measure.volume_eq_prod,
    integral_prod_mul (fun p => conj (source f z p)) (source g z),integral_conj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading
end
