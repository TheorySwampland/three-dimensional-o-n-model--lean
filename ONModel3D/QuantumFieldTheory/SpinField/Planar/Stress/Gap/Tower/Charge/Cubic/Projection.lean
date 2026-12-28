module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Cubic.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Uniform

/-! # Projection onto one fixed magnetic stress schedule -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C p : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {c : Part} {Y Z : Local c n}

open Shell.Visitor (Schedule Uniform physical)

variable {k : ℕ → ℕ} {t a : ℝ}

/-- A convergent change of coefficient does not change the power bound. -/
theorem scale_degree (hd : Y.Degree p) {s : ℕ → ℝ} (ht : Tendsto s atTop (𝓝 a)) :
    (Y.scale s).Degree p := by
  obtain ⟨D,hD,h⟩ := hd
  refine ⟨(|a|+1)*D,by positivity,fun u hu hu' => ?_⟩
  filter_upwards [ht.abs.eventually_le_const (lt_add_one _),h u hu hu'] with j hj he
  change prediction (s j • Y.X j) ⌊u * n j⌋₊ ≤ _
  rw [prediction_smul,mul_assoc]
  exact mul_le_mul hj he (prediction_nonneg _ _) (by positivity)

theorem profile_error (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hp : 3 ≤ p) (hc : ClosedAt ν (magneticTests z) c p)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hd' : Y.Degree 3)
    (hz : Z.Presents ν z (magneticProbe K Δ B) a)
    (hy : Y.Presents ν z (magneticProbe K Δ B) 1)
    (ht' : 0 < t) (hk : Tendsto (fun j => (k j : ℝ) / n j) atTop (𝓝 t)) :
    (Z.perturb 1 (Y.scale (Z.read ν Δ k))).source.Null := by
  have hs := single_of_magnetic hν hS h hB hb
  have hl := hz.read_limit_of_ray hn (hs.continuous c _ (rayConfig_injective c ht'))
    (hs.ray c ht') (spinKernelLimit_of_conformal hν hS h 2) h.normalization ht' hk
  have hY := hy.scale_of_continuous (hs.continuous c) hl
  have he := hz.perturb hY 1
  rw [one_mul,mul_one,add_neg_cancel] at he
  exact null_of_closed (predictionComparison ht) hc hn
    (hd.perturb (scale_degree (hd'.mono hp) hl) 1).source
    (he.invisible hν hS h hn)

/-- Use the antipodal reading at any fixed positive limiting ratio.
The same unit representative works for every insertion, with no
subsequence left in the conclusion. -/
theorem projected_null (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hp : 3 ≤ p) (hc : ClosedAt ν (magneticTests z) c p)
    (hv : Visible ν z (magneticProbe K Δ B) c p)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hd' : Y.Degree 3)
    (hy : Y.Presents ν z (magneticProbe K Δ B) 1)
    (ht' : 0 < t) (hk : Tendsto (fun j => (k j : ℝ) / n j) atTop (𝓝 t)) :
    (Z.perturb 1 (Y.scale (Z.read ν Δ k))).source.Null := by
  intro u hu
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨ψ,hψ,a,hz⟩ := hv _ (hn.comp hφ) _ (hd.along hφ)
  have hθ := hφ.comp hψ.tendsto_atTop
  have he := profile_error hν hS h ht hB hb hp hc (hn.comp hθ)
    (hd.along hθ) (hd'.along hθ) hz (hy.along hθ) ht' (k := k ∘ φ ∘ ψ) (hk.comp hθ)
  exact ⟨ψ,he u hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
