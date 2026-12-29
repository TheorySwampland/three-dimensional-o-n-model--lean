module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Replacement.Kernel

/-!
# Uniform convergence and uniform bounds of the joint words

On compact sets of distinct points a limit along moving centers is
uniform. If all subsequential limits agree, the lattice words converge
for the whole range of small spacings. Without uniqueness every list of
differences is still bounded, with a constant independent of the spacing.
-/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress.Fixed Stress.Fixed.Construction
open Current.Lattice.Bound (uniform_of_subsequence)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a : ℕ → Spacing}
    {U : LocalTensor} {G : Mixed} {n : ℕ}

/-- Uniform convergence of all differences along one sequence. -/
theorem uniform (h : Limit.IsLimit ν z U a G) (ha : Vanishing a) (l : Fin n → Label)
    (D : List (Fin n × Fin 3)) {A : Set (Config 2 n)} (hA : IsCompact A)
    (hi : ∀ x ∈ A, Function.Injective x) :
    TendstoUniformlyOn (fun k x => forwardDifferences (d := 2) (a k).val D
      (latticeCorrelation ν (Joint.observable z U) (a k) l) (Scaling.Collision.cell (a k) ∘ x))
      (partialDerivatives D (G n l)) atTop A := by
  refine uniform_of_subsequence (a := a)
    (F := fun k => latticeCorrelation ν (Joint.observable z U) (a k) l)
    (fun β hβ => ⟨id, tendsto_id, h.converges β hβ n l D⟩) ha ?_ hA hi
  exact (contDiffOn_derivatives (h.smooth l) D).continuousOn.mono fun x hx => hi x hx

/-- If the subsequential kernel is unique, no subsequence is needed. -/
theorem hasLatticeCorrelations_of_unique (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hU : IsLocalTensor ν U) (hT : TensorBound U)
    (hu : ∀ a : ℕ → Spacing, Vanishing a → ∀ H : Mixed, Limit.IsLimit ν z U a H →
      ∀ n (l : Fin n → Label) (x : Config 2 n), Function.Injective x → H n l x = G n l x) :
    HasLatticeCorrelations ν (Joint.observable z U) G := by
  intro n l D A hA hi
  have hd (a : ℕ → Spacing) (ha : Vanishing a) (H : Mixed) (hH : Limit.IsLimit ν z U a H)
      {y : Config 2 n} (hy : Function.Injective y) :
      partialDerivatives D (H n l) y = partialDerivatives D (G n l) y :=
    derivatives_eq_on_injective (hu a ha H hH n l) D hy
  have hv {β : ℕ → Spacing} (hβ : Tendsto β atTop atBot) : Vanishing β :=
    tendsto_spacing_zero.comp hβ
  refine uniform_of_subsequence (a := id)
    (F := fun b => latticeCorrelation ν (Joint.observable z U) b l)
    (fun β hβ => ?_) tendsto_spacing_zero ?_ hA hi
  · obtain ⟨φ, hφ, H, hH⟩ := exists_limit hν hS h hU hT (hv hβ)
    refine ⟨φ, hφ.tendsto_atTop, fun x y hy hx => ?_⟩
    have hc := hH.converges id tendsto_id n l D x y hy hx
    rwa [hd _ ((hv hβ).comp hφ.tendsto_atTop) H hH hy] at hc
  · obtain ⟨β, hβ⟩ := exists_seq_tendsto (atBot : Filter Spacing)
    obtain ⟨φ, hφ, H, hH⟩ := exists_limit hν hS h hU hT (hv hβ)
    refine ((contDiffOn_derivatives (hH.smooth l) D).continuousOn.mono
      fun x hx => hi x hx).congr fun x hx => ?_
    exact (hd _ ((hv hβ).comp hφ.tendsto_atTop) H hH (hi x hx)).symm

/-- It suffices to identify the values of the words along moving centers. -/
theorem hasLatticeCorrelations_of_value (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hU : IsLocalTensor ν U) (hT : TensorBound U)
    (hv : ∀ a : ℕ → Spacing, Vanishing a → ∀ n (l : Fin n → Label) (y : Config 2 n),
      Function.Injective y → ∃ (φ : ℕ → ℕ) (x : ℕ → Fin n → Site), Tendsto φ atTop atTop ∧
        Tendsto (fun k => Stress.position (a (φ k)) ∘ x k) atTop (𝓝 y) ∧
        Tendsto (fun k => latticeCorrelation ν (Joint.observable z U) (a (φ k)) l (x k)) atTop
          (𝓝 (G n l y))) :
    HasLatticeCorrelations ν (Joint.observable z U) G := by
  refine hasLatticeCorrelations_of_unique hν hS h hU hT fun a ha H hH n l y hy => ?_
  obtain ⟨φ, x, hφ, hx, ht⟩ := hv a ha n l y hy
  exact tendsto_nhds_unique ((hH.along hφ).tendsto l hy hx) ht

/-- Every fixed list of differences is bounded on compact sets of distinct
points, for all sufficiently small spacings and all lattice centers. -/
theorem differences_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hU : IsLocalTensor ν U) (hT : TensorBound U)
    (l : Fin n → Label) (D : List (Fin n × Fin 3)) {A : Set (Config 2 n)}
    (hA : IsCompact A) (hi : ∀ x ∈ A, Function.Injective x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : Spacing in atBot, ∀ p : Fin n → Site,
      Stress.position a ∘ p ∈ A → |forwardDifferences (d := 2) a.val D
        (latticeCorrelation ν (Joint.observable z U) a l) p| ≤ C := by
  by_contra hn
  push Not at hn
  obtain ⟨b, hb⟩ := exists_seq_tendsto (atBot : Filter Spacing)
  have hc (k : ℕ) : ∃ a : Spacing, a ≤ b k ∧ ∃ p : Fin n → Site, Stress.position a ∘ p ∈ A ∧
      (k : ℝ) + 1 < |forwardDifferences (d := 2) a.val D
        (latticeCorrelation ν (Joint.observable z U) a l) p| := by
    obtain ⟨a, ⟨p, hp, hq⟩, ha⟩ :=
      ((hn ((k : ℝ) + 1) (by positivity)).and_eventually (eventually_le_atBot (b k))).exists
    exact ⟨a, ha, p, hp, hq⟩
  choose a ha p hp hlarge using hc
  have hv : Vanishing a := tendsto_spacing_zero.comp (tendsto_atBot_mono ha hb)
  obtain ⟨φ, hφ, G, hG⟩ := exists_limit hν hS h hU hT hv
  obtain ⟨y, hy, ψ, hψ, hx⟩ := hA.tendsto_subseq fun k => hp (φ k)
  have hd := hG.converges ψ hψ.tendsto_atTop n l D (fun k => p (φ (ψ k))) y (hi y hy) hx
  have hgrow : Tendsto (fun k => ((φ (ψ k) : ℕ) : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop))
  exact not_tendsto_atTop_of_tendsto_nhds hd.abs
    (tendsto_atTop_mono (fun k => (hlarge (φ (ψ k))).le) hgrow)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact
end
