module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Exterior
import Mathlib.Tactic.Linarith

/-! # Testing against both sides of the lattice mirror

Cut the central cube inside the given exterior word. A bounded exterior
function costs its own amplitude. A magnetic polynomial costs the full
positive second moment formed with absolute coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal} {q : ℤ}

open Stress.Fixed Construction

variable {X H : Observable} {N : ℕ} {x : Site} {A : ℝ} {m : ℕ}

def pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable)
    (x : Site) (H : Observable) :=
  ∫ σ, X (QFTInfra.Lattice.MaximalCorrelation.translate x σ) * H σ ∂ν.toMeasure

structure Test (N : ℕ) (x : Site) (H : Observable) (A : ℝ) : Prop where
  bounded : IsBoundedObservable H
  support : DependsOn H {y | y - x ∉ box (8*N)}
  size : ∀ σ, |H σ| ≤ A

theorem test_price (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 0 < N → ∀ {X : Observable},
      IsBoundedObservable X → DependsOn X (box N : Set Site) →
      ∀ {x : Site} {H : Observable} {A : ℝ}, Test N x H A →
        |pair ν X x H| ≤ C * A * prediction X N := by
  obtain ⟨C,hC,hw⟩ := WallGate.heatedPinning Current.bounded_twist
  refine ⟨C*C,by positivity,?_⟩
  intro N hN X hx hs x H A ht
  obtain ⟨hc,ha⟩ := hw betaChi Threshold.betaChi_pos.le le_rfl N hN
  obtain ⟨out, hb, _⟩ := WallGate.exterior_bound hν hN hC hC hc ha x
  have hh : (∫ σ, |H σ| ∂out.toMeasure) ≤ A :=
    (integral_mono (ht.bounded.integrable out).abs (integrable_const A) ht.size).trans_eq
      (by simp)
  have hp := prediction_nonneg X N
  refine (hb.estimate hν hN hx hs ht.bounded ht.support).trans ?_
  rw [mul_right_comm (C*C) A]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

namespace Magnetic

open ContactGrid

def price (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (b : Spacing) (Y : Finset (Fin m → Site)) (q : (Fin m → Site) → ℝ) :=
  ∫ σ, (polynomial z b (fun _ => 0) Y (fun y => |q y|) σ)^2 ∂ν.toMeasure

theorem polynomial_price (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 0 < N → ∀ {X : Observable},
      IsBoundedObservable X → DependsOn X (box N : Set Site) →
      ∀ {x : Site} {z : Spacing → Spacing} {b : Spacing} {m : ℕ} {Y : Finset (Fin m → Site)}
        {q : (Fin m → Site) → ℝ} {A : ℝ}, 0 ≤ A → price ν z b Y q ≤ A^2 →
        (∀ y ∈ Y, q y ≠ 0 → ∀ i, y i - x ∉ box (8*N)) → ∀ l : Fin m → Fin 2,
        |pair ν X x (polynomial z b l Y q)| ≤ C * A * prediction X N := by
  obtain ⟨C,hC,hw⟩ := WallGate.heatedPinning Current.bounded_twist
  refine ⟨C*C,by positivity,?_⟩
  intro N hN X hx hs x z b m Y q A hA hu hy l
  obtain ⟨hc,ha⟩ := hw betaChi Threshold.betaChi_pos.le le_rfl N hN
  have ht := exterior_polynomial hν hN hC hC hc ha hx hs le_rfl hy z b l
  have hp := prediction_nonneg X N
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_right_comm (C*C) A,mul_pow]
  exact ht.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end
