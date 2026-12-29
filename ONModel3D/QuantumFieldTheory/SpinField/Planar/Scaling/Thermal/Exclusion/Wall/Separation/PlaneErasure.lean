module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WallDensity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Trial

/-! Drop weakly invisible exterior readings from the normalized
preparation. In the lower prediction the magnetic score is included
before taking a finite energy approximation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open scoped Topology
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {D A H : ι → Set Site} {W X : ι → Reading}

variable {I : Type*} {t : ℝ} {g : Sheet h l j t I} {P : ι → Pair} {L : ι → Set Site}

theorem tendsto_inserted {X W : ι → Reading} {c : ℝ}
    (hc : 0 < c) (hm : ∀ᶠ i in l, c ≤ ((fieldMeasure (P i)).mass : ℝ))
    (ht : Tendsto (fun i => ∫ σ, ((P i).X σ * W i σ) * ((P i).Y σ * X i σ) ∂vacuum)
      l (𝓝 0)) :
    Tendsto (fun i => ∫ σ, X i σ * W i σ ∂(normalizedLaw (fieldMeasure (P i))).toMeasure)
      l (𝓝 0) := by
  have hv := ht.abs.const_mul c⁻¹
  rw [abs_zero,mul_zero] at hv
  refine squeeze_zero_norm' ?_ hv
  filter_upwards [hm] with i hi
  have hu : 0 < ((fieldMeasure (P i)).mass : ℝ) := hc.trans_le hi
  have he : (∫ σ, X i σ * W i σ ∂(normalizedLaw (fieldMeasure (P i))).toMeasure) =
      ((fieldMeasure (P i)).mass : ℝ)⁻¹ *
        (∫ σ, ((P i).X σ * W i σ) * ((P i).Y σ * X i σ) ∂vacuum) := by
    rw [normalized_source hu,sourceScale,mul_assoc]
    refine congrArg (((fieldMeasure (P i)).mass : ℝ)⁻¹ * ·) ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [← mul_assoc,unitSource,mul_div_cancel₀ _ (by positivity),Pair.source]
    ring
  rw [Real.norm_eq_abs,he,abs_mul,abs_of_pos (inv_pos.mpr hu)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hc hi) (abs_nonneg _)

theorem Discards.of_plane (hS : IsRawField S) (hg : g.On L)
    {c : ℝ} (hc : 0 < c) (hm : ∀ᶠ i in l, c ≤ ((fieldMeasure (P i)).mass : ℝ))
    (hr : ∀ᶠ i in l, Resets (A i) (H i) ∧ L i ∩ A i ⊆ H i)
    (hs : ∀ᶠ i in l, D i ⊆ A i ∧ DependsOn (P i).X (A i) ∧ DependsOn (P i).Y (L i))
    (hu : ∀ W : ι → Reading, (∀ᶠ i in l, TestBound (W i) 1 ∧ DependsOn (W i) (A i)) →
      ∃ B : ℝ, ∀ᶠ i in l, (∫ σ,
        predictOld (H i) (fun τ => (P i).X τ * W i τ) σ ^ 2 ∂vacuum) ≤ B)
    (hd : ∀ F : Decision I, ∀ ε > (0:ℝ), ∃ (r : ℕ) (Z : Fin r → ι → Reading),
      (∀ᶠ i in l, (∫ σ, (predictOld (H i) (fun τ => (P i).Y τ * g.score F i τ) σ -
        ∑ k, predictOld (H i) (Z k i) σ)^2 ∂vacuum) < ε) ∧
      ∀ k, (∀ᶠ i in l, (∃ C, TestBound (Z k i) C) ∧ DependsOn (Z k i) (L i)) ∧
        ∀ W : ι → Reading, (∀ i, Measurable (W i)) → (∀ i σ, |W i σ| ≤ 1) →
        (∀ᶠ i in l, DependsOn (W i) (D i)) → WeakZero h l j W →
        Tendsto (fun i => ∫ σ, ((P i).X σ * W i σ) * Z k i σ ∂vacuum) l (𝓝 0)) :
    Discards h l j g D (fun i => (normalizedLaw (fieldMeasure (P i))).toMeasure) := by
  intro W hw hb hw' hz F
  have ht (i) : TestBound (W i) 1 := ⟨hw i,hb i⟩
  obtain ⟨B,hB⟩ := hu W ((hw'.and hs).mono fun i hi => ⟨ht i,hi.1.mono hi.2.1⟩)
  apply tendsto_inserted hc hm
  refine Resets.dense hr ?_ ?_ hB ?_
  · filter_upwards [hs,hw'] with i hi hd'
    have hu' : TestBound (P i).X ‖(P i).X‖ :=
      ⟨(P i).X.continuous.measurable,(P i).X.norm_coe_le_norm⟩
    exact ⟨⟨_,hu'.mul (ht i)⟩,fun _ _ he =>
      congrArg₂ (· * ·) (hi.2.1 he) ((hd'.mono hi.1) he)⟩
  · filter_upwards [hs,hg.decision F] with i hi he
    have hu' : TestBound (P i).Y ‖(P i).Y‖ :=
      ⟨(P i).Y.continuous.measurable,(P i).Y.norm_coe_le_norm⟩
    have hv : TestBound (g.score F i) 1 := ⟨(g.valid hS F i).1,(g.valid hS F i).abs⟩
    exact ⟨⟨_,hu'.mul hv⟩,fun _ _ hh => congrArg₂ (· * ·) (hi.2.2 hh) (he hh)⟩
  intro ε hε
  obtain ⟨r,Z,he,hz'⟩ := hd F _ hε
  exact ⟨r,Z,he,fun k => ⟨(hz' k).1,(hz' k).2 W hw hb hw' hz⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
