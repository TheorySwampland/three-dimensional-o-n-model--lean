module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Tail.Average
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Repeated moments of a signed linear sum of magnetic coordinates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Signs.Tail

variable {μ : Channel.State} {A : Finset Tag} {m : Tag → ℝ} {B : Tag → Tag → ℝ}
    {X : Type} [Fintype X]

theorem sum_bound (hw : WordBound μ A m B)
    (t : X → Tag) (k : X → Fin 2) (s : X → ℝ)
    (ht : ∀ x, t x ∈ A) (hs : ∀ x, |s x| = 1) (n : ℕ) :
    |∫ σ, (∑ x, s x * leg (t x) (k x) σ) ^ n ∂μ.toMeasure| ≤
      total (m ∘ t) (fun x y => B (t x) (t y)) (univ : Finset (Fin n)) := by
  have hi (u : Fin n → X) :
      Integrable (fun σ => (∏ i, s (u i)) * ∏ i, leg (t (u i)) (k (u i)) σ) μ.toMeasure :=
    (continuous_const.mul (continuous_finsetProd _ fun i _ => continuous_leg _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ : Channel.Field) :
      (∑ x, s x * leg (t x) (k x) σ) ^ n =
      ∑ u : Fin n → X, (∏ i, s (u i)) * ∏ i, leg (t (u i)) (k (u i)) σ := by
    simpa only [prod_const,card_univ,Fintype.card_fin,prod_mul_distrib] using
      Fintype.prod_sum (fun (_ : Fin n) (x : X) => s x * leg (t x) (k x) σ)
  simp_rw [he]
  rw [integral_finsetSum _ (fun u _ => hi u)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  rw [integral_const_mul,abs_mul,abs_prod]
  simp only [hs,prod_const_one,one_mul]
  exact hw univ (fun i => t (u i)) (fun i => k (u i)) (fun i _ => ht _)

theorem sum_moment [Nonempty X] (hw : WordBound μ A m B) (hB : ∀ i j, B i j = B j i)
    (t : X → Tag) (k : X → Fin 2) (s : X → ℝ)
    (ht : ∀ x, t x ∈ A) (hs : ∀ x, |s x| = 1) (n : ℕ)
    (hm : 0 ≤ first (m ∘ t)) (hb : 0 ≤ second (fun x y => B (t x) (t y)))
    {d : ℝ} (hd : 0 < d)
    (hn : d * first (m ∘ t) + n * second (fun x y => B (t x) (t y)) ≤ d ^ 2) :
    |∫ σ, (∑ x, s x * leg (t x) (k x) σ) ^ n ∂μ.toMeasure| ≤
      (Fintype.card X * d) ^ n := by
  apply (sum_bound hw t k s ht hs n).trans
  have hh := total_le (fun x y => hB (t x) (t y)) hm hb (ι := Fin n)
    hd (by rw [Fintype.card_fin]; exact hn) univ
  simpa only [card_univ,Fintype.card_fin,mul_pow] using hh

end Signs.Tail

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
