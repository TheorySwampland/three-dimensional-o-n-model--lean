module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Series

/-! The linear coefficient on vacuum wedges is a determinant. At
an orthogonal support pair, positivity of the full quadratic forces
the integral of this determinant against the test weight to vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Filter UniformSpace
open scoped Topology InnerProductSpace TensorProduct

namespace Double

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : X → H →L[ℝ] H} {f : X → ℝ}

def determinant (Ω x y : H) (B : H →L[ℝ] H) :=
  ⟪x,B y⟫_ℝ * ⟪Ω,B Ω⟫_ℝ - ⟪x,B Ω⟫_ℝ * ⟪Ω,B y⟫_ℝ

theorem test (Ω x y : H) (B : H →L[ℝ] H) :
    ⟪wedge Ω x,both B B (wedge Ω y)⟫_ℝ = determinant Ω x y B := by
  rw [both_wedge,wedge_inner,determinant]
  ring

theorem test_integral (h : Averaged μ (fun i => f i • both (A i) (A i))) (Ω x y : H) :
    ⟪wedge Ω x,h.total (wedge Ω y)⟫_ℝ =
      ∫ i, f i * determinant Ω x y (A i) ∂μ := by
  rw [h.entry]
  simp only [smul_apply,real_inner_smul_right,test]

theorem test_zero {Ω x y : H} {D : H →L[ℝ] H}
    (h : Averaged μ (fun i => f i • both (A i) (A i))) {V : Space H →L[ℝ] Space H}
    (hp : ∀ t, 0 ≤ ⟪wedge Ω x,series (both D D) h.total V t (wedge Ω y)⟫_ℝ)
    (hc : D Ω = Ω) (hx : ⟪x,Ω⟫_ℝ = 0) (hy : ⟪x,D y⟫_ℝ = 0) :
    (∫ i, f i * determinant Ω x y (A i) ∂μ) = 0 := by
  rw [← test_integral h]
  apply series_zero hp
  rw [test,determinant,hc,hx,hy,zero_mul,zero_mul,sub_zero]

end Double

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
