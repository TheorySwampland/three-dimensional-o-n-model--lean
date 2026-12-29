module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit.Pair

/-!
# Uniform point splitting of the current

The statement along sequences gives uniformity in the point on every
compact set of distinct configurations and in the direction of the pair.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Current.Lattice (SpinPairMeasurement)
open Current.Lattice.PointSplitting (Replaces)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {P : Current.Mixed} {Δ C B : ℝ}
    {U : LocalTensor} {a : ℕ → Spacing} {G : Mixed} {n : ℕ}

/-- The field pair of a split joint kernel, for one limit of lattice words. -/
theorem IsLimit.pair (hG : IsLimit ν z U a G) (ha : Vanishing a)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hB : SpinPairMeasurement ν K Δ C B P)
    (hr : Replaces ν) (hb : BoundedPrediction) (hU : IsLocalTensor ν U) (hT : TameLabels z U)
    (l : Fin n → Label) (I : List (Fin (n + 1) × Fin 3)) (A : Set (Config 2 (n + 1)))
    (hA : IsCompact A) (hi : ∀ x ∈ A, Function.Injective x) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v : Point 2, radius v = 1 → ∀ x ∈ A,
      |partialDerivatives I (splitPair G Δ B t v l) x -
        partialDerivatives I (G (n + 1) (Fin.cons (axial v) l)) x| < ε := by
  by_contra hn
  obtain ⟨t, ht, hf⟩ := frequently_iff_seq_forall.mp
    ((not_eventually.mp hn).and_eventually self_mem_nhdsWithin)
  have hbad (j : ℕ) : ∃ v : Point 2, radius v = 1 ∧ ∃ x ∈ A,
      ε ≤ |partialDerivatives I (splitPair G Δ B (t j) v l) x -
        partialDerivatives I (G (n + 1) (Fin.cons (axial v) l)) x| := by
    have h := (hf j).1
    push Not at h
    exact h
  choose v hv x hx hlarge using hbad
  obtain ⟨⟨v₀, y⟩, ⟨_, hy⟩, φ, hφ, hl⟩ := (sphere_compact.prod hA).tendsto_subseq
    (x := fun j => (v j, x j)) fun j => ⟨hv j, hx j⟩
  have hlv : Tendsto (v ∘ φ) atTop (𝓝 v₀) := (continuous_fst.tendsto _).comp hl
  have hlx : Tendsto (x ∘ φ) atTop (𝓝 y) := (continuous_snd.tendsto _).comp hl
  have h₀ : Tendsto (t ∘ φ) atTop (𝓝 0) :=
    (ht.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop
  have h₁ := hG.pair_tendsto ha hν hS h hB hr hb hU hT l I (fun j => (hf (φ j)).2) h₀
    (fun j => hv (φ j)) hlv (hi y hy) hlx
  have h₂ := hG.axial_continuous ha hU l I (hi y hy) hlx hlv
  have hd := (h₁.sub h₂).abs
  rw [sub_self, abs_zero] at hd
  obtain ⟨j, hj⟩ := (hd.eventually_lt_const hε).exists
  exact (hlarge (φ j)).not_gt hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit
end
