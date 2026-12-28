module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Joint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Away
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Criterion

/-! Comparing with a finite reference pair leaves the normalized
observable unchanged in the speed criterion. In particular, no
time derivative of the spatial cutoff has to be estimated. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail

open Critical NonGaussian MeasureTheory Filter
open Contact (width tendsto_power lower_reference bounded_transport restricted away)
open Speed (spacing error)
open Observation.Lattice (value value_eq)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {ξ τ δ B : ℝ}

theorem comparison (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (i : Separate.Test)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hτ : 0 < τ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hr : ∀ᶠ t in atTop, Charge.Regular (boxSum ν) δ B (meshRadius (spacing t))) :
    ∃ L K C : ℝ, 0 < L ∧ 0 ≤ K ∧ 0 ≤ C ∧ ∀ᶠ t in atTop,
      let a := spacing t
      let m := width ξ τ t
      let q := probe ξ τ t p
      let N := away ν a q m (spinMoment ν (fun _ => 0))
      L ≤ N ∧ |i.n * value ν a i.l i.f / (2 * N)| ≤ K ∧
      |residual ν a p i - restricted ν a q m i| ≤ C * error ξ t ^ min τ (τ * δ) := by
  obtain ⟨L, hL, hl⟩ := lower_reference hν hS hp
  obtain ⟨K, hK, hk⟩ := bounded_coefficient hν hS hp i
  obtain ⟨D, hD, hd⟩ := bounded_transport hν hS (fun _ => 0) (fun _ : Fin 2 => p)
  obtain ⟨C, hC, hc⟩ := joint hν p hξ hξ₁ hτ hδ hB hr
  have he := (tendsto_power hξ (lt_min hτ (mul_pos hτ hδ))).const_mul C
  rw [mul_zero] at he
  refine ⟨L / 2, 2 * K, (K * (2 / L) * D + 2 * K) * C, by positivity, by positivity,
    by positivity, ?_⟩
  filter_upwards [hl, hk, hd, hc, he.eventually_le_const (half_pos hL)] with t hl' hk' hd' hc' he'
  have hcoef : |i.n * value ν (spacing t) i.l i.f /
      (2 * value ν (spacing t) (fun _ => 0) (fun _ : Fin 2 => p))| ≤ K := by
    rw [value_eq _ _ hν hS, value_eq _ _ hν hS]
    exact hk'
  dsimp only
  have hh := Contact.subtraction (F := transported ν (spacing t) i.l i.f) hL hl' hcoef hd'
    he' hc'.1 hc'.2
  simp only [sub_sub_cancel] at hh
  rw [mul_assoc _ C]
  exact hh

variable {H : ℝ → ℝ} {β : ℝ}

theorem bound_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test) (hH : ∀ᶠ t in atTop, 0 ≤ H t)
    (hβ : β < ξ) (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hτ : 0 < τ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hr : ∀ᶠ t in atTop, Charge.Regular (boxSum ν) δ B (meshRadius (spacing t))) :
    Speed.Bound H β (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) ↔
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop,
      |restricted ν (spacing t) (probe ξ τ t p) (width ξ τ t) i| ≤ C * (H t + error β t) := by
  obtain ⟨L, K, D, -, -, hD, hd⟩ := comparison hν hS hp i hξ hξ₁ hτ hδ hB hr
  rw [Estimate.bound_iff hν hS hp i hH (hβ.trans hξ₁).le]
  apply Contact.compare hD
  filter_upwards [hd, hH, Speed.error_rpow_le hβ (lt_min hτ (mul_pos hτ hδ))] with t ht ht' he
  exact ht.2.2.trans (mul_le_mul_of_nonneg_left (he.trans (le_add_of_nonneg_left ht')) hD)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail
