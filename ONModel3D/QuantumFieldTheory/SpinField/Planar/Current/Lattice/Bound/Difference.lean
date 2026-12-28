module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Unique

/-!
# Uniform bounds of all differences

On every compact set of distinct points each fixed list of forward
differences is bounded for all sufficiently small spacings. An unbounded
sequence of readings would have a convergent subsequence.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {n : ℕ}

theorem differences_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (l : Fin n → Label) (D : List (Fin n × Fin 3)) {A : Set (Config 2 n)}
    (hA : IsCompact A) (hi : ∀ x ∈ A, Function.Injective x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : Spacing in atBot, ∀ p : Fin n → Site,
      Stress.position a ∘ p ∈ A → |forwardDifferences (d := 2) a.val D
        (latticeCorrelation ν (observable z) a l) p| ≤ C := by
  by_contra hn
  push Not at hn
  obtain ⟨b, hb⟩ := exists_seq_tendsto (atBot : Filter Spacing)
  have hc (k : ℕ) : ∃ a : Spacing, a ≤ b k ∧ ∃ p : Fin n → Site, Stress.position a ∘ p ∈ A ∧
      (k : ℝ) + 1 < |forwardDifferences (d := 2) a.val D
        (latticeCorrelation ν (observable z) a l) p| := by
    obtain ⟨a, ⟨p, hp, hq⟩, ha⟩ :=
      ((hn ((k : ℝ) + 1) (by positivity)).and_eventually (eventually_le_atBot (b k))).exists
    exact ⟨a, ha, p, hp, hq⟩
  choose a ha p hp hlarge using hc
  have hv : Vanishing a := tendsto_spacing_zero.comp (tendsto_atBot_mono ha hb)
  obtain ⟨φ, hφ, G, hG⟩ := exists_limit hν hS h ht hv
  obtain ⟨y, hy, ψ, hψ, hx⟩ := hA.tendsto_subseq fun k => hp (φ k)
  have hd := hG.converges ψ hψ.tendsto_atTop n l D (fun k => p (φ (ψ k))) y (hi y hy) hx
  have hgrow : Tendsto (fun k => ((φ (ψ k) : ℕ) : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop))
  exact not_tendsto_atTop_of_tendsto_nhds hd.abs
    (tendsto_atTop_mono (fun k => (hlarge (φ (ψ k))).le) hgrow)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound
end
