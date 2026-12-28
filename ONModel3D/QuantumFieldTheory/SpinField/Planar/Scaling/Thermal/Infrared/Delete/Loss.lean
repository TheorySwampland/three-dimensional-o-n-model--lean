module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Delete.Wall

/-! Positive dual estimates on a lattice wall. A continuous ramp recovers
the exact excess, including threshold atoms. A dual cap on an unbounded
reading therefore suffices for a bounded-test comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Delete

open Collision MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction (cubeWall)

/-- Compare readings of the true wall angles after changing a distant
part of the graph. The additive allowance is paid at the test height. -/
def Loss (s : ℕ) (ν π : State) (D d : ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∀ X : Observable, DependsOn X (cubeWall s : Set Site) →
    (∀ σ, 0 ≤ X σ) → (∀ σ, X σ ≤ B) →
    (∫ σ, X σ ∂ν.toMeasure) ≤ D * (∫ σ, X σ ∂π.toMeasure) + B * d

variable {s : ℕ} {ν π : State} {D d B a : ℝ} {X : Observable}

private theorem ramp {ε x : ℝ} (hε : 0 < ε) :
    max 0 x ≤ x * min 1 (max 0 (x / ε)) + ε := by
  by_cases h : 0 ≤ x
  · rw [max_eq_right h, max_eq_right (div_nonneg h hε.le)]
    by_cases h' : ε ≤ x
    · rw [min_eq_left ((one_le_div hε).mpr h'), mul_one]
      exact le_add_of_nonneg_right hε.le
    exact (le_of_not_ge h').trans (le_add_of_nonneg_left
      (mul_nonneg h (le_min zero_le_one (div_nonneg h hε.le))))
  · have hu := le_of_not_ge h
    rw [max_eq_left hu, max_eq_left (div_nonpos_of_nonpos_of_nonneg hu hε.le),
      min_eq_right zero_le_one, mul_zero, zero_add]
    exact hε.le

theorem excess_le (hx : DependsOn X (cubeWall s : Set Site))
    (h : ∀ Y : Observable, DependsOn Y (cubeWall s : Set Site) →
      (∀ σ, 0 ≤ Y σ) → (∀ σ, Y σ ≤ 1) →
      (∫ σ, X σ * Y σ ∂ν.toMeasure) ≤ B * (∫ σ, Y σ ∂ν.toMeasure) + a) :
    (∫ σ, max 0 (X σ - B) ∂ν.toMeasure) ≤ a := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let Y : Observable := ⟨fun σ => min 1 (max 0 ((X σ - B) / ε)),
    continuous_const.min (continuous_const.max ((X.continuous.sub continuous_const).div_const _))⟩
  have hy : DependsOn Y (cubeWall s : Set Site) := fun _ _ he =>
    congrArg (fun x => min 1 (max 0 ((x - B) / ε))) (hx he)
  have hu := h Y hy (fun _ => le_min zero_le_one (le_max_left _ _)) (fun _ => min_le_left _ _)
  have hi := (X.continuous.mul Y.continuous).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have hj := (continuous_const.mul Y.continuous).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (f := fun σ => B * Y σ) (.of_compactSpace _)
  have hk : Continuous fun σ => max 0 (X σ - B) :=
    continuous_const.max (X.continuous.sub continuous_const)
  have he (σ) : max 0 (X σ - B) ≤ X σ * Y σ - B * Y σ + ε := by
    rw [← sub_mul]
    exact ramp hε
  have hv := integral_mono (hk.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hi.sub hj).add (integrable_const ε)) he
  rw [integral_add' (hi.sub hj) (integrable_const ε), integral_sub' hi hj,
    integral_const_mul, integral_const, probReal_univ, one_smul] at hv
  simp only [Pi.mul_apply] at hv
  linarith only [hu, hv]

theorem Loss.compare (h : Loss s ν π D d) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hx : DependsOn X (cubeWall s : Set Site)) (hp : ∀ σ, 0 ≤ X σ)
    (hc : ∀ Y : Observable, DependsOn Y (cubeWall s : Set Site) → (∀ σ, 0 ≤ Y σ) →
      (∫ σ, X σ * Y σ ∂ν.toMeasure) ≤ B * ∫ σ, Y σ ∂ν.toMeasure) :
    (∫ σ, X σ ∂ν.toMeasure) ≤ D * (∫ σ, X σ ∂π.toMeasure) + B * d := by
  have he := excess_le (ν := ν) (B := B) (a := 0) hx fun Y hy hy' _ =>
    (hc Y hy hy').trans (le_add_of_nonneg_right le_rfl)
  let F : Observable := ⟨fun σ => min B (X σ), continuous_const.min X.continuous⟩
  have hf : DependsOn F (cubeWall s : Set Site) := fun _ _ e => congrArg (min B) (hx e)
  have hu := h B hB F hf (fun σ => le_min hB (hp σ)) (fun _ => min_le_left _ _)
  have hi := integral_mono (F.continuous.integrable_of_hasCompactSupport
    (μ := π.toMeasure) (.of_compactSpace _))
    (X.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun _ => min_le_right _ _)
  have hj := integral_sub (X.continuous.integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _))
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hh (σ) : X σ - F σ = max 0 (X σ - B) := by
    change X σ - min B (X σ) = _
    rcases le_total B (X σ) with hk | hk
    · rw [min_eq_left hk, max_eq_right (sub_nonneg.mpr hk)]
    · rw [min_eq_right hk, sub_self, max_eq_left (sub_nonpos.mpr hk)]
  simp only [hh] at hj
  linarith only [hu, he, hj, mul_le_mul_of_nonneg_left hi hD]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Delete
end
