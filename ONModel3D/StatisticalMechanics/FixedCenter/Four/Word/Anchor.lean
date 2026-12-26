module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Endpoint

/-! The original-site harmonic has a nonnegative integral under the same angular tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}

variable [Fintype V] [Fintype E] [Fintype J] (G : Graph N V E)
  (ξ : J → XY.Charge (Table V E)) (b : J → ℝ) (q : XY.Charge (Table V E))

theorem profile_anchor (hs : 0 < s) (i : V) (k : ℕ) :
    Integrable (fun p => amplitude G p i k * weight G s ξ b (anchor i k) p) (radial N V E) ∧
    (∫ x, Harmonic.endpoint G.a G.b G.c G.d k (x.1.1 i) * tilt G s ξ b x ∂G.snap s) =
      ∫ p, amplitude G p i k * weight G s ξ b (anchor i k) p ∂radial N V E := by
  have h₁ := profile_marked G ξ b (anchor i k) hs (continuous_amplitude G i k).measurable
    (fun p => (abs_of_nonneg (amplitude_nonneg G p i k)).trans_le (amplitude_le G p i k))
  simpa only [amplitude_clear, inserted, ← mul_assoc, endpoint] using h₁

theorem integrable_endpoint (s : ℝ) (i : V) (k : ℕ) :
    Integrable (fun x => Harmonic.endpoint G.a G.b G.c G.d k (x.1.1 i) * tilt G s ξ b x)
      (G.snap s) := by
  have hm := (continuous_amplitude G i k).measurable.comp (View.continuous_record G s).measurable
  simp_rw [← endpoint G s _ i k, mul_assoc]
  refine (integrable_tilt G s ξ b).mono'
    (hm.mul (measurable_inserted G s ξ b (anchor i k))).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (amplitude_nonneg G _ _ _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (amplitude_le G _ _ _)).trans
    (inserted_abs G s ξ b (anchor i k) x)

theorem anchor_nonneg (hs : 0 < s) (hb : ∀ j, 0 ≤ b j) (i : V) (k : ℕ) :
    0 ≤ ∫ x, Harmonic.endpoint G.a G.b G.c G.d k (x.1.1 i) * tilt G s ξ b x ∂G.snap s := by
  rw [(profile_anchor G ξ b hs i k).2]
  exact integral_nonneg_of_ae ((Projection.ae_positive N V E).mono fun p hp =>
    mul_nonneg (amplitude_nonneg G p i k) (weight_nonneg G hs ξ hb (anchor i k) hp))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
