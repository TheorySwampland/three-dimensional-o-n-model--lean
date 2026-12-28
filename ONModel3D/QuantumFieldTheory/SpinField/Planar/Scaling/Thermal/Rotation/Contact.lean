module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Outer

/-! Recover equality of full variances from equality of all exterior
integrals and equality of the integrated diagonal traces. No assumption
on the absence of a contact term enters this argument. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase OrderedPhase.Rotation
open scoped Topology

variable {f g : RealTest}

private theorem contact_error (β : Band) (j : ℕ)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
    {δ ε : ℝ} (hε : 0 < ε)
    (he : ∀ z : Point 2, ‖z‖ < δ →
      |gridAverage (scale j) f f z - gridAverage (scale j) g g z| ≤
        ε * gridAverage (scale j) plateau plateau z) :
    |((∫ z, pairDensity β j z * gridAverage (scale j) f f z) -
      (∫ z, pairDensity β j z * gridAverage (scale j) g g z)) -
      ((∫ z in outside δ, pairDensity β j z * gridAverage (scale j) f f z) -
       (∫ z in outside δ, pairDensity β j z * gridAverage (scale j) g g z))| ≤
      ε * ∫ z, pairDensity β j z * gridAverage (scale j) plateau plateau z := by
  have hf' := integrable_pairDensity_mul β j hf
  have hg' := integrable_pairDensity_mul β j hg
  have hp := integrable_pairDensity_mul β j (f := plateau) plateauBump.hasCompactSupport
  have hs := measurableSet_outside δ
  have hi : Integrable (fun z => pairDensity β j z * gridAverage (scale j) f f z -
      pairDensity β j z * gridAverage (scale j) g g z) := hf'.sub hg'
  rw [← integral_sub hf' hg', ← integral_sub hf'.integrableOn hg'.integrableOn,
    ← integral_indicator hs, ← integral_sub hi (hi.indicator hs), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hi.sub (hi.indicator hs)).abs (hp.const_mul ε) fun z => ?_)
  have hn := pairDensity_nonneg β j z
  by_cases hz : z ∈ outside δ
  · rw [Set.indicator_of_mem hz, sub_self, abs_zero]
    exact mul_nonneg hε.le (mul_nonneg hn (gridAverage_plateau_nonneg _ _))
  · rw [Set.indicator_of_notMem hz, sub_zero, ← mul_sub, abs_mul, abs_of_nonneg hn,
      mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left (he z
      ((Collision.norm_le_radius z).trans_lt (lt_of_not_ge hz))) hn

variable {b : ℕ → Band} {u : ℕ → ℕ} {P : FieldLaw 2} {C : Point 2 → ℝ}

theorem variance_of_exterior (hu : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P)
    (hc : ∀ z : Point 2, z ≠ 0 → Tendsto (fun i => pairDensity (b i) (u i) z) atTop (𝓝 (C z)))
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
    (he : averaged f f 0 = averaged g g 0)
    (ho : ∀ δ : ℝ, 0 < δ → (∫ z in outside δ, C z * averaged f f z) =
      ∫ z in outside δ, C z * averaged g g z) :
    (∫ ω, (ω (directionTest first f)) ^ 2 ∂P.toMeasure) =
      ∫ ω, (ω (directionTest first g)) ^ 2 ∂P.toMeasure := by
  have hp := grid_variance hl plateau plateauBump.hasCompactSupport
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := hid.mul_const (∫ ω, (ω (directionTest first plateau)) ^ 2 ∂P.toMeasure)
  rw [zero_mul] at ht
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  refine sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto ht ?_))
  filter_upwards [hpos] with ε hε
  obtain ⟨δ,hδ,N,hN⟩ := trace_control hu hf hg he hε
  have h₁ := (grid_variance hl f hf).sub (grid_variance hl g hg)
  have h₂ := (outer_limit hu hc f hf hδ).sub (outer_limit hu hc g hg hδ)
  have hlim := (h₁.sub h₂).abs
  rw [ho δ hδ, sub_self, sub_zero] at hlim
  exact le_of_tendsto_of_tendsto hlim (hp.const_mul ε)
    ((eventually_ge_atTop N).mono fun i hi => contact_error _ _ hf hg hε (hN i hi))

theorem rotationalVariance_of_density (hu : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P)
    (hc : ∀ z : Point 2, z ≠ 0 → Tendsto (fun i => pairDensity (b i) (u i) z) atTop (𝓝 (C z)))
    (hr : ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.transpose * Q = 1 → Q.det = 1 →
      ∀ z, C (Q.mulVec z) = C z) :
    Spectral.RotationalVariance P first := by
  intro Q hQ hd f hf
  refine variance_of_exterior hu hl hc (Spectral.compact_rotation Q hQ hf) hf ?_
    (fun δ _ => outer_rotation Q hQ hd (hr Q hQ hd) f δ)
  rw [averaged_rotation Q hQ hd, Matrix.mulVec_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
