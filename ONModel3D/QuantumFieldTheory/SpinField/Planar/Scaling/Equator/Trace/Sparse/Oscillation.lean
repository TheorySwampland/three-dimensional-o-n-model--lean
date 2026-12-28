module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite boundary oscillation tests for tensor adjustments -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open ProbabilityTheory
open StatisticalMechanics hiding shift
open Stress.Fixed (gibbsAverage)
open Stress.Fixed.Shell.Slide (bounded_flip)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
variable {Λ : Finset Site}

variable {a : ℝ} {U : Column}

theorem prediction_oscillation (hx : IsBoundedObservable X) {c : ℝ}
    (h : ∀ σ, |gibbsAverage Λ X σ - c| ≤ a) (ν : Collision.State) :
    variance (gibbsAverage Λ X) ν.toMeasure ≤ a^2 := by
  have h₀ : ∀ᵐ σ ∂ν.toMeasure, gibbsAverage Λ X σ ∈ Set.Icc (c-a) (c+a) := by
    filter_upwards with σ
    rcases abs_le.mp (h σ) with ⟨h₁,h₂⟩
    constructor <;> linarith only [h₁,h₂]
  have hp := variance_le_sq_of_bounded h₀ (hx.gibbsAverage Λ).1.aemeasurable
  rwa [show ((c+a)-(c-a))/2 = a by ring] at hp

/-- Oscillation is computed by a finite spin update. It does not
involve a reflected covariance or a lattice limit. -/
def Oscillation (d : ℕ) (X : Observable) (a : ℝ) : Prop :=
  ∃ (Λ : Finset Site) (U : Column), Interior Λ (gap d) ∧ Ready U ∧ divergence U = X ∧
    ∀ i, ∃ c : ℝ, ∀ σ, |gibbsAverage Λ (U i) σ - c| ≤ a

theorem Oscillation.adjust (h : Oscillation d X a) (hν : IsFreeBoundaryState betaChi ν)
    (ha : 0 ≤ a) : Adjustment ν d X a := by
  obtain ⟨L,V,hL,hv,he,hp⟩ := h
  refine Adjustment.of_update hν hL hv he ha (fun i => ?_)
  obtain ⟨_,hi⟩ := hp i
  exact prediction_oscillation (hv i).1 hi ν

theorem Oscillation.of_pointwise (hu : Ready U) {c : Fin 3 → ℝ}
    (h : ∀ i σ, |U i σ - c i| ≤ a) (d : ℕ) :
    Oscillation d (divergence U) a := by
  refine ⟨∅,U,by intro x hx; simp at hx,hu,rfl,fun i => ⟨c i,fun σ => ?_⟩⟩
  let μ := updateLaw betaChi ∅ σ
  have he : gibbsAverage ∅ (U i) σ - c i = ∫ τ, U i τ - c i ∂μ.toMeasure := by
    rw [integral_sub ((hu i).1.integrable μ) (integrable_const _),integral_const,
      probReal_univ,one_smul]
    rfl
  rw [he]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono (((hu i).1.integrable μ).sub (integrable_const _)).abs
      (integrable_const a) (h i)).trans_eq (by simp))

variable {F : ℕ → Observable} {q B : ℝ}

theorem Stable.of_oscillation (hν : IsFreeBoundaryState betaChi ν)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ d in atTop, Oscillation (2*d) (F (2*d) - F d) η) :
    Stable ν F := by
  intro ε hε
  filter_upwards [h (Real.sqrt (ε/3)) (by positivity)] with d hd
  have hh := (hd.adjust hν (Real.sqrt_nonneg _)).lift
  rwa [Real.sq_sqrt (by positivity),show 3*(ε/3) = ε by ring] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
