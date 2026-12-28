module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Cubic.Stable

/-! # Joint limits of cubic observables calibrated at moving positive radii -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Cubic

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

variable {m : ℕ} {y : Config 2 m} {q : ℕ → Fin m → Site}

open Construction.Displacement.Report (SingleBox)
/-- The calibration radii of the individual slots may vary independently.
Only their ratios to the inverse mesh must stay in a compact subset of
the positive half-line. -/
theorem joint (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hs : SingleBox ν) :
    ∃ p : ℝ, 3 < p ∧ p ≤ 4 ∧ ∀ (n : ℕ → ℕ), Tendsto n atTop atTop →
      ∀ (m : ℕ) (l : Fin m → Letter n), (∀ i, Allowed p (l i)) →
      ∀ a : Fin m → ℝ, (∀ i, ∃ (k : ℕ → ℕ) (u v : ℝ), 0 < u ∧
        (∀ᶠ j in atTop, (k j : ℝ) / n j ∈ Set.Icc u v) ∧
          Tendsto (moving ν Δ k (l i)) atTop (𝓝 (a i))) →
      ∀ y : Config 2 m, Function.Injective y → ∀ q : ℕ → Fin m → Site,
        Tendsto (fun j => position (mesh (n j)) ∘ q j) atTop (𝓝 y) →
        Tendsto (fun j => PointSource.reading ν (source z) l j (q j)) atTop
          (𝓝 ((∏ i, a i) * Multiple.kernel ν z Δ B m (symbol ∘ l) y)) := by
  obtain ⟨p,hp,hp',he⟩ := cubic_range hν hS h ht hB hb hs
  refine ⟨p,hp,hp',fun n hn m l hl a ha y hy q hx => ?_⟩
  have hl' (i) : Tendsto (coefficient ν Δ (l i)) atTop (𝓝 (a i)) := by
    obtain ⟨k,u,v,hu,hk,ha⟩ := ha i
    exact coefficient_limit hν hS h hB hb (fun c => (he c).2) hn (hl i) hu hk ha
  have h₁ := kernel_limit hν hS h ht hB hb hp.le he hn l hl hy hx
  have h₂ := (tendsto_finsetProd Finset.univ fun i _ => hl' i).mul_const
    (Multiple.kernel ν z Δ B m (symbol ∘ l) y)
  simpa only [sub_add_cancel,zero_add] using h₁.add h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Cubic
end
