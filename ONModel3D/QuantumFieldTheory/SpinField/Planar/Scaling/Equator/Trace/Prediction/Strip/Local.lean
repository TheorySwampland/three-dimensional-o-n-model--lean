module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Stencil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm

/-! # A common local mirror with one spatial step

The observable is multiplied by the inverse mesh. Its support
contains only the shifted sensor and remains independent of the
transverse summation radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal} {q : ℤ}

open Stress.Fixed
open Prediction.Magnetic
open Difference (step thicken)

namespace Strip

variable {S : LatticeFamily} {z : Spacing → Spacing} {p : RealTest}
    {w : Word} {b : Spacing} {e : Experiment ν}

def source (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : Stencil) (j : ℕ) : Observable :=
  ((j+1:ℕ):ℝ) • T.scalar ν 1

def mirror (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : Stencil) (j : ℕ) : Mirror ν :=
  { T.mirror ν 1 with trace := scale (T.mirror ν 1).trace ((j+1:ℕ):ℝ) }

theorem price (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : Stencil) (j N : ℕ) :
    prediction (source ν T j) N = ((j+1:ℕ):ℝ) * prediction (T.scalar ν 1) N := by
  rw [source,prediction_smul,abs_of_nonneg (Nat.cast_nonneg _)]

theorem scaled_support {T : Stencil} {j R : ℕ}
    (h : DependsOn (source ν T j) (box R : Set Site)) :
    DependsOn (T.scalar ν 1) (box R : Set Site) := by
  intro σ τ he
  exact mul_left_cancel₀ (show ((j+1:ℕ):ℝ) ≠ 0 by positivity) (h he)

theorem control (hν : IsFreeBoundaryState betaChi ν) (T : ℕ → Stencil) (K N : ℕ → ℕ)
    (hr : ∀ j, (T j).region ⊆ box (K j))
    (hn : Reach N) (hs : Shrinks (fun j => extent (T j) 1 (K j)) N)
    (hp : ∀ u : ℝ, 0 < u → u ≤ 1 → ∃ C : ℝ, ∀ᶠ j in atTop,
      prediction (source ν (T j) j) (radius N u j) ≤ C) :
    Control (fun j => mirror ν (T j) j) 0 (fun j => extent (T j) 1 (K j)) N where
  bounded j := (IsBoundedObservable.of_continuous
    ((T j).continuous_scalar ν 1)).smul ((j+1:ℕ):ℝ)
  support j := by
    have h := ((T j).depends_scalar ν 1).mono (Finset.coe_subset.mpr (footprint (hr j) 1))
    intro σ τ he
    have he' := dependsOn_box_mono (Nat.le_add_right _ (2*((T j).base-1)).natAbs) h he
    exact congrArg (fun x : ℝ => ((j+1:ℕ):ℝ) * x) he'
  axis _ := rfl
  center := .of_forall fun j => by
    change (∫ σ, ((j+1:ℕ):ℝ) * (T j).scalar ν 1 σ ∂ν.toMeasure) = 0
    rw [integral_const_mul,center_scalar hν,mul_zero]
  level := .of_forall fun j => by
    change -(extent (T j) 1 (K j) : ℤ) ≤ 2 * ((T j).base - 1)
    unfold extent
    omega
  reach := hn
  shrinks := hs
  price := hp

end Strip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end
