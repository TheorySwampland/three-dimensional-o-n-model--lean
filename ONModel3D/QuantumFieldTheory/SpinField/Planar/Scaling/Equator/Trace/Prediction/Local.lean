module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Detection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! # Bounded short mirror readings of local scalar representatives

All bounds concern the actual spin observables. The free-shell price
at one thirty-second of the requested distance controls the reflected
square at half that distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal} {q : ℤ}

open Stress.Fixed

/-- A local centered representative, its support radius and an outer
lattice radius. Bounds are only required at fixed fractions of the outer
radius. Neither the value nor its variance has to be uniformly bounded. -/
structure Control (X : ℕ → Mirror ν) (i : Fin 3) (R N : ℕ → ℕ) : Prop where
  bounded : ∀ j, IsBoundedObservable (X j).trace.value
  support : ∀ j, DependsOn (X j).trace.value (box (R j) : Set Site)
  axis : ∀ j, (X j).axis = Normal.axis i
  center : ∀ᶠ j in atTop, (∫ σ, (X j).trace.value σ ∂ν.toMeasure) = 0
  level : ∀ᶠ j in atTop, -(R j : ℤ) ≤ (X j).level
  reach : Reach N
  shrinks : Shrinks R N
  price : ∀ u : ℝ, 0 < u → u ≤ 1 → ∃ C : ℝ, ∀ᶠ j in atTop,
    prediction (X j).trace.value (radius N u j) ≤ C

def reflected (X : ℕ → Mirror ν) (i : Fin 3) (N : ℕ → ℕ) (u : ℝ) (j : ℕ) :=
  Shell.mirror ν (turn i (X j).trace.value) (radius N u j)

variable {X : ℕ → Mirror ν} {i : Fin 3} {R N : ℕ → ℕ}

theorem Control.outer (h : Control X i R N) :
    ∃ C : ℝ, ∀ᶠ j in atTop, prediction (X j).trace.value (N j) ≤ C := by
  simpa [radius] using h.price 1 one_pos le_rfl

theorem Control.samples (h : Control X i R N) (hν : IsFreeBoundaryState betaChi ν) :
    Samples X (reflected X i N) := by
  intro u hu hu'
  have hv : 0 < u/32 := by positivity
  have hh := half_pos hu
  obtain ⟨d,hd⟩ := h.reach.fraction hh
  obtain ⟨A,hA⟩ := h.price _ hv (by linarith)
  obtain ⟨C,hC,hw⟩ := Construction.WallGate.heatedPinning Current.bounded_twist
  refine ⟨d,(C*A)^2,?_⟩
  filter_upwards [hd,hA,h.shrinks.inside hv,h.reach.positive hv,h.center,h.level]
    with j hj ha hs hp hz hl
  let a := radius N (u/32) j
  let b := radius N (u/2) j
  let c := radius N u j
  have hab : 16*a ≤ b := multiply_radius N hv.le (by norm_num; linarith) j
  have hbc : 2*b ≤ c := multiply_radius N hh.le (by norm_num; linarith) j
  change j+1 ≤ b*d at hj
  change R j ≤ a at hs
  change 0 < a at hp
  let k := ((X j).level + 2*b).toNat
  let m := 2 * (c-b)
  have hk : (X j).level - k = -(2*(b:ℤ)) := by unfold k; omega
  have hm : (X j).level - (m+k:ℕ) = -(2*(c:ℤ)) := by unfold m; omega
  refine ⟨m,k,hj.trans (Nat.mul_le_mul_right d (by unfold m; omega)),?_,
    mirror_square hν (h.axis j) hz hm⟩
  rw [mirror_square hν (h.axis j) hz hk]
  have hx := turn_bounded i (h.bounded j)
  have hu := Shell.mirror_le_prediction_bounded hν hp hC
    (hw betaChi Threshold.betaChi_pos.le le_rfl a hp).1 hx
    (turn_support i (dependsOn_box_mono hs (h.support j))) (s := b) (by omega)
  rw [turn_prediction] at hu
  exact pow_le_pow_left₀ (Shell.mirror_nonneg ..)
    (hu.trans (mul_le_mul_of_nonneg_left ha hC.le)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end
