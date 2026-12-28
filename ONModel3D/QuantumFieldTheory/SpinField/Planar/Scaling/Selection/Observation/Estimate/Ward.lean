module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Bound
import Mathlib.Tactic.FieldSimp

/-! The shell coefficient is identical for each leg of the word and
each leg of the reference pair. Subtract it exactly, before estimating
the error from all sampled tuples. The estimate uses no upper bound on
that coefficient or on the number of shells. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate

open Critical NonGaussian MeasureTheory Filter
open Speed (spacing error)
open Observation.Lattice (value value_eq)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {H : ℝ → ℝ} {β ξ r C q : ℝ}

private theorem cancel {M N n x y d B A F : ℝ} (hN : 0 < N)
    (hb : |n * M / (2 * N)| ≤ B) (hx : |x - n * d * M| ≤ A) (hy : |y - 2 * d * N| ≤ F) :
    |x - n * M / (2 * N) * y| ≤ A + B * F := by
  rw [show x - n * M / (2 * N) * y =
    x - n * d * M - n * M / (2 * N) * (y - 2 * d * N) by field_simp; ring]
  refine (abs_sub _ _).trans (add_le_add hx ?_)
  rw [abs_mul]
  exact mul_le_mul hb hy (abs_nonneg _) ((abs_nonneg _).trans hb)

theorem residual_of_ward (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (i : Separate.Test) (h₀ : 0 ≤ q) (h₁ : q < 1) (hC : 0 ≤ C)
    (hH : ∀ᶠ t in atTop, 0 ≤ H t)
    (h : ∀ᶠ t in atTop, ∃ T : Insertion (spacing t),
      T.Ward ν i.l i.f q (C * (H t + error ξ t ^ r)) (C * error ξ t ^ r) ∧
      T.Ward ν (fun _ => 0) (fun _ : Fin 2 => p) q (C * (H t + error ξ t ^ r))
        (C * error ξ t ^ r)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop,
      |residual ν (spacing t) p i| ≤ K * (H t + error ξ t ^ r) := by
  obtain ⟨P, hP, hp'⟩ := mass_bound hν i.f
  obtain ⟨Q, hQ, hq'⟩ := mass_bound hν (fun _ : Fin 2 => p)
  obtain ⟨B, hB, hb⟩ := bounded_coefficient hν hS hp i
  have hq := sub_pos.mpr h₁
  refine ⟨(C + i.n * 27 * (1 - q)⁻¹ * C * P) + B * (C + 2 * 27 * (1 - q)⁻¹ * C * Q),
    by positivity, ?_⟩
  filter_upwards [h, hH, hb, eventually_pos hν hS hp] with t ht ht' hb' hv
  obtain ⟨T, hf, hg⟩ := ht
  have he := Real.rpow_pos_of_pos (Speed.error_pos ξ t) r
  have hD : 0 ≤ C * (H t + error ξ t ^ r) := by positivity
  have hF := T.ward_bound hν h₀ h₁ hD (hp' _) hf
  have hY := T.ward_bound hν h₀ h₁ hD (hq' _) hg
  rw [Nat.cast_ofNat] at hY
  have hN : 0 < value ν (spacing t) (fun _ => 0) (fun _ : Fin 2 => p) := by
    rw [value_eq _ _ hν hS]
    change 0 < variance (boxLaw hν S t) p
    rw [boxLaw, variance_law ν hS]
    exact sq_pos_of_pos (mul_pos (Subtype.property _) hv)
  have hb'' : |i.n * value ν (spacing t) i.l i.f /
      (2 * value ν (spacing t) (fun _ => 0) (fun _ : Fin 2 => p))| ≤ B := by
    rw [value_eq _ _ hν hS, value_eq _ _ hν hS]
    exact hb'
  refine (cancel hN hb'' hF hY).trans ?_
  have hE := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left ht' : error ξ t ^ r ≤ H t + error ξ t ^ r) hC
  exact (add_le_add (add_le_add hE le_rfl)
    (mul_le_mul_of_nonneg_left (add_le_add hE le_rfl) hB)).trans_eq (by ring)

/-- The same original lattice insertion works for both moments, at each
time independently. Only the geometric ratio is fixed along the tail. -/
theorem bound_of_ward (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (i : Separate.Test) (h₀ : 0 ≤ q) (h₁ : q < 1) (hC : 0 ≤ C)
    (hH : ∀ᶠ t in atTop, 0 ≤ H t) (hβ : β ≤ 1) (hβξ : β < ξ) (hr : 0 < r)
    (h : ∀ᶠ t in atTop, ∃ T : Insertion (spacing t),
      T.Ward ν i.l i.f q (C * (H t + error ξ t ^ r)) (C * error ξ t ^ r) ∧
      T.Ward ν (fun _ => 0) (fun _ : Fin 2 => p) q (C * (H t + error ξ t ^ r))
        (C * error ξ t ^ r)) :
    Speed.Bound H β (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) := by
  obtain ⟨_, hK, hk⟩ := residual_of_ward hν hS hp i h₀ h₁ hC hH h
  exact bound hν hS hp i hH hβ hβξ hr hK hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate
