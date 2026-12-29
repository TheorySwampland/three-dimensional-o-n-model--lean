module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Average.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Color.Half

/-! Averaging a signed response contracts its variation
in every integral norm and every positive integer moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Symmetry

open Reference MeasureTheory Filter Stress Recovery.Smooth.Exterior
open Recovery.Letter.Restart.Symmetry (Group3 point_linear spin)
open Meet.Restart.Tagged.Omit (transform spatial internal)
open QFTInfra.Foundation
open scoped ENNReal Classical

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {Δ a : ℝ}
    {V : Field 2 → A → ℝ} (φ : Group3 →* Equiv.Perm A)

theorem norm_bound {p : ℝ≥0∞}
    (ht : ∀ g, MeasurePreserving (transform g) μ.toMeasure μ.toMeasure)
    (hV : MemLp (Variation V) p μ.toMeasure) (hp : 1 ≤ p) :
    lpNorm (Variation (average φ V)) p μ.toMeasure ≤ lpNorm (Variation V) p μ.toMeasure := by
  let N := (Fintype.card Group3:ℝ)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let F (g : Group3) := Variation V ∘ transform g
  have hf (g) : MemLp (F g) p μ.toMeasure := hV.comp_measurePreserving (ht _)
  have he (g) : lpNorm (F g) p μ.toMeasure = lpNorm (Variation V) p μ.toMeasure := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hV.aestronglyMeasurable (ht _))
  refine (lpNorm_mono_real
    ((memLp_finsetSum' Finset.univ (fun g _ => hf g)).const_smul N⁻¹)
    (f := Variation (average φ V)) ?_).trans ?_
  · intro ω
    rw [Real.norm_of_nonneg (variation_nonneg _ _),Pi.smul_apply,Finset.sum_apply]
    exact average_variation φ V ω
  rw [lpNorm_const_smul]
  refine (mul_le_mul_of_nonneg_left (lpNorm_sum_le (fun g _ => hf g) hp)
    (by positivity)).trans_eq ?_
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change ‖N⁻¹‖ * (N * lpNorm (Variation V) p μ.toMeasure) = _
  rw [Real.norm_of_nonneg (by positivity),inv_mul_cancel_left₀ hn.ne']

private theorem mem (hi : ∀ b, Measurable[information (core a)] fun ω => V ω b)
    (hb : ∃ C, ∀ ω, Variation V ω ≤ C) (p : ℝ≥0∞) :
    MemLp (Variation V) p μ.toMeasure := by
  obtain ⟨C,hC⟩ := hb
  have hm : Measurable (Variation V) :=
    Finset.measurable_sum _ fun b _ => ((hi b).mono (information_le _) le_rfl).abs
  refine MemLp.of_bound hm.aestronglyMeasurable C (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (variation_nonneg V ω)]
  exact hC ω

theorem average_norm (hμ : ConformalLaw μ Δ) (ho : Critical.Interaction.OrthogonalLaw μ)
    (hi : ∀ b, Measurable[information (core a)] fun ω => V ω b)
    (hb : ∃ C, ∀ ω, Variation V ω ≤ C) {p : ℕ} (hp : 0 < p) :
    lpNorm (Variation (average φ V)) p μ.toMeasure ≤ lpNorm (Variation V) p μ.toMeasure :=
  norm_bound φ (transform_ae hμ ho) (mem hi hb p) (by exact_mod_cast hp)

theorem average_moment (hμ : ConformalLaw μ Δ) (ho : Critical.Interaction.OrthogonalLaw μ)
    (hi : ∀ b, Measurable[information (core a)] fun ω => V ω b)
    (hb : ∃ C, ∀ ω, Variation V ω ≤ C) (p : ℕ) :
    (∫ ω, Variation (average φ V) ω ^ p ∂μ.toMeasure) ≤
      ∫ ω, Variation V ω ^ p ∂μ.toMeasure := by
  rcases p.eq_zero_or_pos with rfl | hp
  · simp only [pow_zero,le_refl]
  have hb' : ∃ C, ∀ ω, Variation (average φ V) ω ≤ C := by
    obtain ⟨C,hC⟩ := hb
    exact ⟨C,average_bounded φ hC⟩
  rw [Color.moment_eq hp (variation_nonneg _)
      (mem (μ := μ) (average_inside φ hi) hb' p).aestronglyMeasurable,
    Color.moment_eq hp (variation_nonneg _)
      (mem (μ := μ) hi hb p).aestronglyMeasurable]
  exact pow_le_pow_left₀ lpNorm_nonneg (average_norm φ hμ ho hi hb hp) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Symmetry
end
