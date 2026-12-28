module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Pack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Uniform

/-!
# Compactness for sequences of local readings

All finite magnetic words use one extraction. The joint analytical
profile controls arbitrary mixed differences on separated compact sets.
Restricting its center to zero gives the band estimates.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ}

namespace Local.Degree

/-- The same extraction handles all derivative orders and allows further
cofinal reindexing. The pure magnetic sector is unchanged. -/
theorem exists_presents_derivatives (hd : Z.Degree p) (hn : Tendsto n atTop atTop)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (G : ScalarStressKernel 2 (Fin 2)),
      (Z.along hφ.tendsto_atTop).Presents ν z G 1 ∧
      (Z.along hφ.tendsto_atTop).Profile ν z G ∧
      ∀ (m : ℕ) (l : Fin m → Fin 2), G m (.inl ∘ l) = K m l := by
  obtain ⟨φ, hφ, H, hH⟩ := hd.source.exists_profile hn hν hS h ht
  let G := Compact.pack K c H
  have hG : (Z.along hφ.tendsto_atTop).Profile ν z G := by
    unfold Local.Profile G
    rw [Compact.jointTarget_pack]
    exact hH
  exact ⟨φ, hφ, G, hG.presents, hG, Compact.pack_spin K c H⟩

theorem exists_presents_analytic (hd : Z.Degree p) (hn : Tendsto n atTop atTop)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (G : ScalarStressKernel 2 (Fin 2)),
      (Z.along hφ.tendsto_atTop).Presents ν z G 1 ∧
      ∀ {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m}, Function.Injective (withCenter y) →
        AnalyticAt ℝ (target G c l) y := by
  obtain ⟨φ, hφ, G, hp, hg, _⟩ := hd.exists_presents_derivatives hn hν hS h ht
  exact ⟨φ, hφ, G, hp, fun {_} l {_} hy => hg.analytic_target l hy⟩

theorem exists_presents (hd : Z.Degree p) (hn : Tendsto n atTop atTop)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (G : ScalarStressKernel 2 (Fin 2)),
      (Z.along hφ.tendsto_atTop).Presents ν z G 1 ∧
      ∀ {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m}, Function.Injective (withCenter y) →
        ContinuousAt (target G c l) y := by
  obtain ⟨φ, hφ, G, hp, hg⟩ := hd.exists_presents_analytic hn hν hS h ht
  exact ⟨φ, hφ, G, hp, fun {_} l {_} hy => (hg l hy).continuousAt⟩

end Local.Degree

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
