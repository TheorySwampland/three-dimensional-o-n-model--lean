module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Fill.Packing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Fill.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Fill.Limit

/-! Conditional expectations on open sets are strong limits of
predictions on finite unions of cubes with disjoint closures. The
initial cubes can be retained at every stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Fill

open MeasureTheory Critical NonGaussian Scaling Filter QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {W X : Set (Point 2)} {D : ℕ → Set (Point 2)}

open Strong.Magnetic (Window info info_le info_mono)

theorem convergence (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hm : Monotone D) (ho : ∀ n, IsOpen (D n)) (hs : ∀ n, D n ⊆ W)
    (hv : ∀ᵐ x ∂(volume : Measure (Point 2)), x ∈ W → x ∈ ⋃ n, D n)
    (F : Field 2 → ℝ) (hF : MemLp F 2 μ.toMeasure) :
    Tendsto (fun n => ∫ ω,
      ((μ.toMeasure[F | info W]) ω - (μ.toMeasure[F | info (D n)]) ω)^2 ∂μ.toMeasure)
      atTop (𝓝 0) := by
  have hm' : Monotone (fun n => info (D n)) := fun _ _ hmn => info_mono (hm hmn)
  exact Limit.converges μ.toMeasure hm' (info_le W) (fun n => info_mono (hs n))
    (generate (reading hν hS ha h hμ hm ho hv)) hF

theorem exhaust (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hW : IsOpen W) (hX : Patch W X) :
    ∃ D : ℕ → Set (Point 2), (∀ n, Patch W (D n)) ∧ (∀ n, X ⊆ D n) ∧
      ∀ F : Field 2 → ℝ, MemLp F 2 μ.toMeasure →
        Tendsto (fun n => ∫ ω,
          ((μ.toMeasure[F | info W]) ω - (μ.toMeasure[F | info (D n)]) ω)^2 ∂μ.toMeasure)
          atTop (𝓝 0) := by
  obtain ⟨D,hm,hd,hi,hv⟩ := packed hW hX
  exact ⟨D,hd,hi,convergence hν hS ha h hμ hm (fun n => open_set (hd n))
    (fun n => subset_closure.trans (hd n).subset) hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Fill
end
