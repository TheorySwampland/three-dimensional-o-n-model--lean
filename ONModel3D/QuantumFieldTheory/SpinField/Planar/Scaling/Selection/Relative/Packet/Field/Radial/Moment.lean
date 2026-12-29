module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mixture.Definition

/-! The actual child observations satisfy a uniform mixed-moment
estimate. Both copies are pulled back along one dilation before
the two normalized field coordinates are introduced. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial

open Critical MeasureTheory QFTInfra.Foundation Stress Reference
open Equator.Rigid (normalizedLaw)
open Recovery.Smooth.Exterior (information information_le core)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ a : ℝ} (s : System Q Δ) (c : Spacing)
    {f : Field 2 → ℝ} {i : Site}

include s in
theorem norm_eq (hf : Measurable[information (core a)] f)
    (hi : MemLp (lift Q c i f) 2 (normalizedLaw Q).toMeasure) :
    ‖hi.toLp _‖ ^ 2 = ∫ ω, f ω ^ 2 ∂(Q.map fun ω => c.val • ω).toMeasure := by
  rw [← integral_sq c s.covariance s.positive hf i,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hi.coeFn_toLp] with ω hω
  rw [Real.inner_apply,hω,sq]

include s in
theorem separated_lift (ha : a < 1/2) (m : ℕ) (I : Finset Site) (ε : ℝ) (he : 0 < ε) :
    let π := Q.map fun ω => c.val • ω
    ∃ C ≥ (0:ℝ), ∀ f : Field 2 → ℝ, Measurable[information (core a)] f →
      (∃ B, ∀ ω, |f ω| ≤ B) → ∀ i j : ↥I, 8 ≤ ‖i.val-j.val‖ →
      (∫ ω, f (child Δ m ω i.val) * f (child Δ m ω j.val) ∂π.toMeasure) ≤
        ε * (∫ ω, f ω ^ 2 ∂π.toMeasure) + C * (∫ ω, |f ω| ∂π.toMeasure) ^ 2 := by
  intro π
  obtain ⟨D,hD,h⟩ := equal_norm s I ε he
  refine ⟨D,hD,fun f hf hb i j hij => ?_⟩
  obtain ⟨hi,hi'⟩ := support c s.regular ha hf hb i.val
  obtain ⟨hj,hj'⟩ := support c s.regular ha hf hb j.val
  have hi'' := norm_eq s c hf hi
  have hj'' := norm_eq s c hf hj
  have hn := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hj''.trans hi''.symm)
  have ht := h i j hij _ hi' _ hj' hn
  have hw : (∫ ω, |hj.toLp _ ω| ∂(normalizedLaw Q).toMeasure) =
      ∫ ω, |f ω| ∂π.toMeasure := by
    refine (integral_congr_ae ?_).trans (integral_abs c s.covariance s.positive hf j.val)
    filter_upwards [hj.coeFn_toLp] with ω hω
    rw [hω]
  rw [hi'',hw] at ht
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans ht)
  let Y := fun ω : Field 2 =>
    f (ω.comp (Reference.translate i.val)) * f (ω.comp (Reference.translate j.val))
  have hu := hf.mono (information_le _) le_rfl
  have hy : Measurable Y := (hu.comp (Meet.Restart.measurable_shift i.val)).mul
    (hu.comp (Meet.Restart.measurable_shift j.val))
  have hd : MeasurePreserving (Sensor.D Δ m) π.toMeasure π.toMeasure :=
    Sensor.preserving (Recovery.Layer.Match.Sphere.conformal_map s.covariance c.val) m
  have hY := integral_map hd.measurable.aemeasurable
    (hy.aestronglyMeasurable (μ := π.toMeasure.map (Sensor.D Δ m)))
  rw [hd.map_eq] at hY
  refine hY.symm.trans ?_
  refine (integral_mul c s.positive hf i.val j.val).symm.trans ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hi.coeFn_toLp,hj.coeFn_toLp] with ω hw hv
  rw [Real.inner_apply,hw,hv,mul_comm]

variable {A : Type} [Fintype A]

include s in
theorem mixed (ha : a < 1/2) (m p : ℕ) (I : Finset Site) (φ : Group3 →* Equiv.Perm A) :
    let π := Q.map fun ω => c.val • ω
    ∀ ε > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ V, Tangent π a φ V →
      ∀ i j : ↥I, 8 ≤ ‖i.val-j.val‖ →
        (∫ ω, Real.sqrt ((Mixture.X Δ m i.val V ω)^p) *
          Real.sqrt ((Mixture.X Δ m j.val V ω)^p) ∂π.toMeasure) ≤
          ε * Mixture.B π p V + C * Mixture.R π p V := by
  intro π ε he
  obtain ⟨C,hC,h⟩ := separated_lift s c ha m I ε he
  refine ⟨C,hC,fun V hv i j hij => ?_⟩
  let f := fun ω => Real.sqrt (Variation V ω ^ p)
  have hm : Measurable[information (core a)] f := by
    let _ : MeasurableSpace (Field 2) := information (core a)
    exact ((Finset.measurable_sum _ fun b _ => (hv.inside b).abs).pow_const _).sqrt
  obtain ⟨B,hB⟩ := hv.bounded
  have hb (ω) : |f ω| ≤ Real.sqrt (B ^ p) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (pow_le_pow_left₀ (variation_nonneg _ _) (hB ω) p)
  have ht := h f hm ⟨_,hb⟩ i j hij
  simp only [f,Real.sq_sqrt (pow_nonneg (variation_nonneg V _) p),
    abs_of_nonneg (Real.sqrt_nonneg _)] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial
end
