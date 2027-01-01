module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Average

/-! The same real weight can be passed through every column of
a sampled row and tested by any linear functional on the jet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module

variable {R J I Y : Type} [CommRing R] [CommRing J] [Algebra ℝ R] [Algebra ℝ J]
    [Fintype I] [MeasurableSpace Y] {ν : Measure Y}
    (π : R →ₐ[ℝ] J) (T : I → J)
    {g : Y → ℝ} {p : Y → I → R} {v : I → R}

theorem row_integral
    (h : ∀ i (φ : Dual ℝ R),
      Integrable (fun y => g y * φ (p y i)) ν ∧
      φ (v i) = ∫ y, g y * φ (p y i) ∂ν) (μ : Dual ℝ J) :
    Integrable (fun y => g y * μ (row π T (p y))) ν ∧
    μ (row π T v) = ∫ y, g y * μ (row π T (p y)) ∂ν := by
  have hi (i) : Integrable (fun y => g y * μ (π (p y i) * T i)) ν :=
    (h i (test π (T i) μ)).1
  simp only [row,map_sum,Finset.mul_sum]
  exact ⟨integrable_finsetSum _ (fun i _ => hi i),
    (Finset.sum_congr rfl (fun i _ => (h i (test π (T i) μ)).2)).trans
      (integral_finsetSum _ fun i _ => hi i).symm⟩

theorem row_region {Z : Set Y} (hZ : MeasurableSet Z) {H : Y → J}
    (he : ∀ y ∈ Z, row π T (p y) = H y)
    (h : ∀ i (φ : Dual ℝ R),
      Integrable (fun y => Z.indicator g y * φ (p y i)) ν ∧
      φ (v i) = ∫ y, Z.indicator g y * φ (p y i) ∂ν) (μ : Dual ℝ J) :
    IntegrableOn (fun y => g y * μ (H y)) Z ν ∧
    μ (row π T v) = ∫ y in Z, g y * μ (H y) ∂ν := by
  have hh : (fun y => Z.indicator g y * μ (row π T (p y))) =
      Z.indicator (fun y => g y * μ (H y)) := by
    funext y
    by_cases hy : y ∈ Z
    · rw [Set.indicator_of_mem hy,Set.indicator_of_mem hy,he y hy]
    rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem hy,zero_mul]
  have hx := row_integral π T (p := p) (v := v) h μ
  rw [hh,integrable_indicator_iff hZ,integral_indicator hZ] at hx
  exact hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
