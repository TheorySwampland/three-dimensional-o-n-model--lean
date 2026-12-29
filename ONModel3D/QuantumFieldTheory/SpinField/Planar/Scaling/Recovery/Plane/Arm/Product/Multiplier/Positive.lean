module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Positive.Integral

/-! A positive operator commuting with measurable cuts is detected by one strictly positive pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory
open scoped InnerProductSpace

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

private theorem cut_inner_left (s : Set X) (hs : MeasurableSet s) (f g : Lp ℂ 2 μ) :
    ⟪cut μ s hs f, g⟫_ℂ = ∫ z in s, ⟪f z, g z⟫_ℂ ∂μ := by
  rw [L2.inner_def, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [cut_ae μ s hs f] with z hz
  rw [hz]
  by_cases h : z ∈ s <;> simp [h]

theorem test_zero (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (x y : Lp ℂ 2 μ)
    (hx : ∀ᵐ z ∂μ, 0 < (x z).re ∧ (x z).im = 0)
    (hy : ∀ᵐ z ∂μ, 0 < (y z).re ∧ (y z).im = 0)
    (hp : ∀ f, 0 ≤ (⟪f, T f⟫_ℂ).re ∧ (⟪f, T f⟫_ℂ).im = 0)
    (hc : ∀ s (hs : MeasurableSet s), Commute T (cut μ s hs))
    (hxy : ⟪x, T y⟫_ℂ = 0) : T = 0 := by
  have hcomm (s : Set X) (hs : MeasurableSet s) :
      T (cut μ s hs y) = cut μ s hs (T y) :=
    congrArg (fun U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ => U y) (hc s hs).eq
  have hTy : T y = 0 := by
    refine vector_zero_of_local_positive x y (T y) hx hy (fun s hs => ?_) hxy
    have hidem : cut μ s hs * cut μ s hs = cut μ s hs := by
      simpa only [Set.inter_self] using cut_mul μ s s hs hs
    have hcut : cut μ s hs (cut μ s hs y) = cut μ s hs y :=
      congrArg (fun U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ => U y) hidem
    have he : ⟪cut μ s hs y, T (cut μ s hs y)⟫_ℂ = ∫ z in s, ⟪y z, (T y) z⟫_ℂ ∂μ := by
      rw [hcomm s hs, ← ContinuousLinearMap.adjoint_inner_left, cut_adjoint, hcut]
      exact cut_inner_left μ s hs y (T y)
    rw [← he]
    exact hp (cut μ s hs y)
  have hy' : ∀ᵐ z ∂μ, y z ≠ 0 := by
    filter_upwards [hy] with z hz
    intro he
    exact hz.1.ne' (congrArg Complex.re he)
  have hadj (f : Lp ℂ 2 μ) : T.adjoint f = 0 := by
    refine vector_zero_of_local_zero y (T.adjoint f) hy' fun s hs => ?_
    rw [← cut_inner_left μ s hs, T.adjoint_inner_right, hcomm s hs, hTy, map_zero, inner_zero_left]
  ext1 f
  change T f = 0
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← T.adjoint_inner_right, hadj, inner_zero_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
