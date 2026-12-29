module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Iterate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Active

/-! The terminal bound uses initial and rough estimates for the whole
shell hierarchy. The exterior data may support several insertions. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap

open Filter MeasureTheory QFTInfra.Foundation
open Thermal.Exclusion.Delete.Exterior

theorem hierarchy {M : ℝ} (hm : 0 ≤ M) :
    ∀ᶠ ρ : ℝ in atTop, ∀ (G : Shell.Slots → ℝ → ℝ) {L b : ℝ},
      0 ≤ L → 0 ≤ b → Shell.Ward ρ G →
      (∀ s, Shell.Valid s → |G s 0| ≤ Packing.density M s * L) →
      (∀ s, Shell.Valid s → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |G s t| ≤ Packing.density M s * b) →
      |G [] 1| ≤ 2 * L := by
  obtain ⟨A, hA, ha⟩ := Shell.active
  let := Shell.area_finite
  obtain ⟨B, K, hg⟩ := Packing.geometry (E := Point 2)
    (by simp [QFTInfra.Foundation.Point]) Shell.area_le Shell.fraction_pos Shell.fraction_le
  let J := A * M * Packing.rate Shell.fraction B K
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * J)]
    with ρ hρ hJ
  intro G L b hL hb hW hstart hrough
  have hρ' := zero_lt_one.trans_le hρ
  have hsmall : A / ρ * M * Packing.rate Shell.fraction B K ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hρ']
    change J ≤ (1 / 2) * ρ
    linarith
  have h : Packing.Hierarchy Shell.area Shell.fraction M (A / ρ) L b (Shell.extend G) := by
    refine ⟨?_, ?_, fun s hs t ht => hW.step (ha ρ hρ t ht s Shell.area) hs ht⟩
    · intro s hs
      by_cases hi : Shell.Inside s
      · rw [Shell.extend_eq hi, Real.norm_eq_abs]
        exact hstart s ⟨hs, hi⟩
      · simp only [Shell.extend, ite_eq_right hi, norm_zero]
        exact mul_nonneg (Packing.density_nonneg hm s) hL
    · intro s hs t ht
      by_cases hi : Shell.Inside s
      · rw [Shell.extend_eq hi, Real.norm_eq_abs]
        exact hrough s ⟨hs, hi⟩ t ht
      · simp only [Shell.extend, ite_eq_right hi, norm_zero]
        exact mul_nonneg (Packing.density_nonneg hm s) hb
  have hterminal := h.twice hg hm (div_nonneg hA.le hρ'.le) hL hb hsmall
  rwa [Shell.extend_eq Shell.empty_inside, Real.norm_eq_abs] at hterminal

theorem hierarchy_physical {M : ℝ} (hm : 0 ≤ M) :
    ∀ᶠ ρ : ℝ in atTop, ∀ (G : Shell.Slots → ℝ → ℝ) {L b : ℝ},
      0 ≤ L → 0 ≤ b →
      (∀ s, Shell.Valid s → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ Q : Point 2 → Stress.Tensor,
        Shell.Flow.Physical G s ρ t Q ∧ HasDerivAt (G s)
          (∫ y, Shell.Flow.work Q (Shell.Flow.field (Packing.sites s) ρ t) y) t) →
      (∀ s, Shell.Valid s → |G s 0| ≤ Packing.density M s * L) →
      (∀ s, Shell.Valid s → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |G s t| ≤ Packing.density M s * b) →
      |G [] 1| ≤ 2 * L := by
  filter_upwards [hierarchy hm, Shell.Flow.ready] with ρ hρ hr
  intro G L b hL hb hphys hstart hrough
  exact hρ G hL hb (Shell.Flow.ward hr hphys) hstart hrough
