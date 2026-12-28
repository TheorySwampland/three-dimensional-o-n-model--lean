module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Meter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Uniform

/-!
# Uniform comparison for a given calibration

The moving estimate applies to the actual pair of references of the given
calibration. It never changes the widths, coefficients or measured factors.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Calibrated

open Calibration

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B ε C : ℝ}
    {z : Spacing → Spacing} {D : Calibration} {c : Part}

/-- A reference from an arbitrary calibration is controlled after a finite
initial interval. This step uses only the one-scale comparison and slow variation. -/
theorem reference (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : FiniteComparison ν Δ c ε C) :
    let V := template Δ B z (D.base c) (polarization c)
    ∃ H θ e t₀, Tolerance ε C H θ e ∧ Reference ν Δ c ε H V (D.base c).val t₀ ∧
      ∀ n, t₀ ≤ n → D.factor c n = antipodal ν Δ c V n := by
  let V := template Δ B z (D.base c) (polarization c)
  have hV : Admissible c V := admissible_template _ _ _ _ _
  have hr := (D.base c).pos
  have hsup : DependsOn V (box (D.base c).val : Set Site) :=
    template_dependsOn _ _ _ _ _
  obtain ⟨_, _, hcal⟩ := h
  obtain ⟨hp, he, hs, _⟩ := hcal c
  have hb := hf.prediction_bound hε hr hV hsup hp hs he
  obtain ⟨H, θ, e, hH, ht⟩ := Tolerance.exists_margin hε C (1 + 2 * |C| * 2 ^ ε)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1
    (hb.and (he.and (eventually_ge_atTop (D.base c).val)))
  refine ⟨H, θ, e, t₀, ht, ⟨hV, hsup, hr, (ht₀ _ le_rfl).2.2, ?_, ?_⟩,
    fun n hn => (ht₀ n hn).2.1⟩
  · intro n hn
    rw [← (ht₀ n hn).2.1]
    exact hp n
  · intro n hn
    rw [← (ht₀ n hn).2.1]
    exact (ht₀ n hn).1.mono (mul_le_mul_of_nonneg_right
      (by linarith [ht.height]) (hp n).le)

/-- Both clauses of the moving-width comparison hold for the original
calibration. All thresholds precede the choice of support and probe. -/
theorem moving_comparison (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : FiniteComparison ν Δ c ε C) (hm : MeterBound ν Δ c ε) :
    MovingComparison ν Δ B z D c ε (ε / 2) := by
  let V := template Δ B z (D.base c) (polarization c)
  obtain ⟨H, θ, e, t₀, htol, href, he⟩ := h.reference hε hf
  obtain ⟨A, hA, K₀, hm₀⟩ := hm
  let L := 1 + 2 * H * A
  have hH := htol.height
  have hL : 0 < L := by unfold L; positivity
  refine ⟨4 * 2 ^ (ε / 2) * L, by positivity, fun d hd => ?_⟩
  obtain ⟨K, hK, hc⟩ := href.uniform htol hf (div_pos hd hL)
  let K' := max K (max K₀ t₀)
  have hK' : K ≤ K' := le_max_left _ _
  have hK₀ : K₀ ≤ K' := (le_max_left _ _).trans (le_max_right _ _)
  have hK₁ : t₀ ≤ K' := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K', hK.trans_le hK', fun r hr t ht X hX hsup M hM => ?_⟩
  have hr' := (D.base c).pos.trans_le hr
  have ht₀ := hK₁.trans ((Nat.le_mul_of_pos_right K' hr').trans ht)
  have hm₁ := hm₀ r hr' t ((Nat.mul_le_mul_right _ hK₀).trans ht) X hX hsup M hM
  have hbound : M + 2 * H * |antipodal ν Δ c X t| ≤ L * M := by
    unfold L
    linarith [mul_le_mul_of_nonneg_left hm₁ (show 0 ≤ 2 * H by positivity)]
  have heq : D.factor c =ᶠ[atTop] antipodal ν Δ c V := eventually_atTop.2 ⟨_, he⟩
  have hcoeff : D.coefficient c X = leading ν Δ c (antipodal ν Δ c V) X :=
    (h.coefficient_eq_leading hX).trans (leading_congr heq)
  obtain ⟨h₁, h₂⟩ := hc r hr t ((Nat.mul_le_mul_right _ hK').trans ht) X hX hsup M hM
  rw [hcoeff, he t ht₀]
  constructor
  · refine h₁.trans ((mul_le_mul_of_nonneg_left hbound (div_pos hd hL).le).trans ?_)
    rw [← mul_assoc, div_mul_cancel₀ _ hL.ne']
  · intro n hn
    refine (h₂ n hn).mono ?_
    exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans (by ring_nf; exact le_rfl)

end Calibrated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
