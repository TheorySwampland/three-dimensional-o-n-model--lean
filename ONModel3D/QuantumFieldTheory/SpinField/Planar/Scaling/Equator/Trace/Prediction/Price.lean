module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
import Mathlib.Tactic.Linarith

/-! # The free prediction is detected by bounded reflected readings

Detection is applied only after selecting a sequence on which every
fixed fractional mirror would vanish. The original test may vary with
the precision and may have contributions on both sides of the mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal} {q : ℤ}

open Stress.Fixed

variable {X : ℕ → Mirror ν} {i : Fin 3} {R N : ℕ → ℕ} {A ε : ℝ}
    {a : ℕ → ℝ} {r : ℕ → ℕ → ℝ}

theorem Control.vanishes (h : Control X i R N) (hν : IsFreeBoundaryState betaChi ν)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hy : ∀ u : ℝ, 0 < u → u < 1 →
      Tendsto (reflected X i N u ∘ φ) atTop (𝓝 0)) :
    Tendsto (fun k => prediction (X (φ k)).trace.value (N (φ k))) atTop (𝓝 0) := by
  have ht := Shell.detects hν Current.bounded_twist (N ∘ φ) (R ∘ φ)
    (fun k => turn i (X (φ k)).trace.value) (h.reach.grows.comp hφ)
    (fun k => turn_bounded i (h.bounded (φ k)))
    (fun k => turn_support i (h.support (φ k)))
    (fun d => hφ.eventually (h.shrinks d))
  simp only [turn_prediction] at ht
  refine ht ?_ hy
  intro u hu hu'
  obtain ⟨C,hC⟩ := h.price u hu hu'.le
  exact ⟨C,hφ.eventually hC⟩

theorem Control.matches (h : Control X i R N) (hν : IsFreeBoundaryState betaChi ν)
    (he : 0 < ε) (hA : 0 ≤ A)
    (ha : ∀ᶠ j in atTop, |a j| ≤ A * prediction (X j).trace.value (N j) + ε/2) :
    Match X a ε := by
  obtain ⟨B,hB⟩ := h.outer
  refine detected he.le (h.samples hν) ⟨A*B+ε/2,?_⟩ ?_
  · filter_upwards [hB,ha] with j hj hh using hh.trans
      (add_le_add (mul_le_mul_of_nonneg_left hj hA) le_rfl)
  intro φ hφ hy
  have hz := (h.vanishes hν hφ hy).const_mul A
  rw [mul_zero] at hz
  filter_upwards [hφ.eventually ha,hz.eventually_le_const (half_pos he)] with j hj hh
  exact hj.trans ((add_le_add hh le_rfl).trans_eq (add_halves ε))

theorem reads (hν : IsFreeBoundaryState betaChi ν)
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop,
      ∃ (i : Fin 3) (R N : ℕ → ℕ) (A : ℝ), Control X i R N ∧ 0 ≤ A ∧
        ∀ᶠ j in atTop, |r s j| ≤ A * prediction (X j).trace.value (N j) + ε) :
    Mirror.Reads X r := by
  intro ε he
  filter_upwards [hp _ (half_pos he)] with s hs
  obtain ⟨i,R,N,A,h,hA,ha⟩ := hs
  exact h.matches hν he hA ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end
