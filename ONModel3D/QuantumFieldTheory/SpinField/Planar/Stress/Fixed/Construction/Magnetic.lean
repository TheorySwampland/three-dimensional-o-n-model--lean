module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Start.Normalization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Reconstruction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Converse

/-!
# Joint separated construction without an initial continuum tensor

The magnetic four-point function is used twice. First it calibrates the
two fixed templates, then it determines the full conformal transformation
law of the reconstructed mixed kernel. There is no smeared stress or
Ward assumption in either step.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}

/-- Estimates common to the two polarizations. The parameters of a
single calibration work on every sequence of meshes. -/
structure TemplateBounds (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (Δ B : ℝ) (D : Calibration) : Prop where
  calibrated : Calibrated ν Δ B z D
  estimates : ∃ ε C F : ℝ, 0 < ε ∧ (∀ c, FiniteComparison ν Δ c ε C) ∧
    (∀ c, MeterBound ν Δ c ε) ∧ (∀ c, TemplateStart ν Δ B z c ε F)

theorem bounds_of_four (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (ha : Inversion.HighModes K) {Q : Gap.Tests}
    (hcl : ∀ c, Gap.ClosedAt ν Q c 3)
    (hid : ∀ c, ∃ p A, 3 < p ∧ Gap.Identified ν Q Δ c p A) :
    ∃ R₀ : ℕ+, ∀ base : Part → ℕ+, (∀ c, R₀ ≤ base c) →
      ∃ D, D.base = base ∧ TemplateBounds ν z Δ B D := by
  obtain ⟨ε, C, F, hε, hf, hm, hs, ⟨R₀, hc⟩, _⟩ := calibration_of_response hν hS h
    (Start.response_of_four hν hS h hB hb ha) (predictionComparison ht)
    (Shell.initial hν hS h ht) hcl hid
  refine ⟨R₀, fun base hbase => ?_⟩
  obtain ⟨D, hbase', hD⟩ := hc base hbase
  exact ⟨D, hbase', hD, ε, C, F, hε, hf, hm, hs⟩

/-- The continuum data away from the collision locus, together with
all lattice differences. The tensor labels retain their own slots. -/
structure SeparatedStress (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (K : Kernel 2) (Δ B : ℝ) (D : Calibration)
    (G : ScalarStressKernel 2 (Fin 2)) : Prop where
  positive : 0 < B
  shear : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)
  magnetization : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
    G n (.inl ∘ l) x = K n l x
  conformal : G.IsConformal (fun _ => Δ)
  threePoint : HasStressThreePoint G Δ
  splitting : HasPointSplitting G Δ B
  separated : ∀ a, Vanishing a → Separated ν Δ B z D (correlations G) a

theorem TemplateBounds.separated (hd : TemplateBounds ν z Δ B D)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (ha : Inversion.HighModes K) :
    SeparatedStress ν z K Δ B D (referenceKernel ν Δ B z D) := by
  obtain ⟨ε, C, F, hε, hf, _, hs⟩ := hd.estimates
  have hw := wall_of_twist hν ht
  have hp := spin_of_twist hν hS h ht
  have hv := Reconstruction.referenceValue hν hS h hd.calibrated hε hf hs hp hw
  have hsplit := Reconstruction.pointSplitting hν hS h hd.calibrated hε hf hs hp hw
  have hm := hv.magnetization (spinKernelLimit_of_conformal hν hS h)
  have hΔ := one_half_pos.trans h.lower
  have hc := Inversion.isConformal_of_modes hν hS h hm
    (hv.smooth_of_reflection (Threshold.reflected hν).1) hv.permutation (hv.positive hν)
    hv.polarized hsplit (show Inversion.charge Δ B ≠ 0 by
      unfold Inversion.charge
      exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (mul_ne_zero (by positivity) hB)) ha
  have h₃ := threePoint_of_shear h hc (hm 4) hsplit hB hb
  exact ⟨positive_of_splitting hΔ hc hsplit h₃, hb, hm, hc, h₃, hsplit, fun _ ha' =>
    hv.separated_of_calibrated hν hS h hd.calibrated hε hf hs hp hw ha'⟩

/-- The two-point normalization is already fixed at separated points. -/
theorem SeparatedStress.twoPoint (hg : SeparatedStress ν z K Δ B D G)
    (y : Point 2) (hy : y ≠ 0) (A E : Tensor) (hA : A.IsSymm) (ha : A.trace = 0)
    (he : E.trace = 0) :
    G 2 ![.inr A, .inr E] ![0, y] = stressCoefficient Δ B * reflectedPair y A E / radius y ^ 6 :=
  twoPoint_of_splitting hg.conformal hg.threePoint hg.splitting y hy A E hA ha he

theorem SeparatedStress.reads (hg : SeparatedStress ν z K Δ B D G)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    Reads μ Δ B (K 4) (correlations G) := by
  refine ⟨fun n l => hg.conformal.smooth n (continuumLabel ∘ l),
    ⟨M, h.reconstruction.1,
      representsSeparated_spinSector h.separated hg.conformal.smooth hg.magnetization⟩,
    hg.magnetization 4, ?_⟩
  intro y hy A E hA ha _ he
  have hl : continuumLabel ∘ ![Label.tensor A, Label.tensor E] =
      ![.inr A, .inr E] := by
    funext i
    fin_cases i <;> rfl
  rw [correlations, hl]
  exact hg.twoPoint y hy A E hA ha he

/-- For all sufficiently large pairs of fixed radii, separately chosen,
the measured coefficients generate the same magnetic law and the
reference readings have the full smooth separated limit. -/
theorem separated_of_four
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (ha : Inversion.HighModes K) {Q : Gap.Tests}
    (hcl : ∀ c, Gap.ClosedAt ν Q c 3)
    (hid : ∀ c, ∃ p A, 3 < p ∧ Gap.Identified ν Q Δ c p A) :
    ∃ R₀ : ℕ+, ∀ base : Part → ℕ+, (∀ c, R₀ ≤ base c) →
      ∃ D, D.base = base ∧ TemplateBounds ν z Δ B D ∧
        SeparatedStress ν z K Δ B D (referenceKernel ν Δ B z D) ∧
        Reads μ Δ B (K 4) (correlations (referenceKernel ν Δ B z D)) := by
  obtain ⟨R₀, hR⟩ := bounds_of_four hν hS h ht hB hb ha hcl hid
  refine ⟨R₀, fun base hbase => ?_⟩
  obtain ⟨D, he, hD⟩ := hR base hbase
  have hg := hD.separated hν hS h ht hB hb ha
  exact ⟨D, he, hD, hg, hg.reads h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
