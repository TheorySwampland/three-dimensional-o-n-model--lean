module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Cross.Linear

/-! The variation of an exterior source test can be priced
by the derivative of the separated point covariance. The
identity holds at a fixed lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Insertion
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Cross

variable {F : Frame} {A : Observable} {u : ℝ}

variable {f g : ℝ → Point 2 → ℝ} {X D : ℝ → Observable}

theorem cov_point (hρ : 0 < F.ρ) (hf : Curve f g) (hx : Tangent X D)
    {Y : Observable} (hy : IsBoundedObservable Y) :
    HasDerivAt (fun r => cov F (f r) (X r) Y)
      (cov F (f 0) (D 0) Y + cum F (f 0) (X 0) (F.field (g 0)) Y) 0 := by
  refine (cov_derivative hρ hf hx (Tangent.constant hy)).congr_deriv ?_
  rw [cum_swap _ _ _ Y]
  have hz : F.mean (f 0) 0 = 0 := by
    simpa only [zero_smul,zero_mul] using mean_smul F (f 0) 0 0
  simp [cov,hz]

def remote (F : Frame) (f : ℝ → Point 2 → ℝ) (X : ℝ → Observable) (y : Point 2) :=
  deriv (fun r => cov F (f r) (X r) (F.point y)) 0

theorem outside (hρ : 0 < F.ρ) (hf : Curve f g) (hx : Tangent X D)
    {b : Point 2 → ℝ} (hb : Measurable b) (hi : Integrable b) :
    Integrable (fun y => b y * remote F f X y) ∧
    HasDerivAt (fun r => cov F (f r) (X r) (F.field b))
      (∫ y, b y * remote F f X y) 0 := by
  have hw := (weight_tangent hρ hf).bounded.1
  have h₁ := Density.covariance hρ hi hw hx.bounded.2
  have h₂ := Density.cumulant hρ hi hw hx.bounded.1 (hf.field hρ).bounded.2
  have he (y : Point 2) : remote F f X y =
      cov F (f 0) (D 0) (F.point y) +
        cum F (f 0) (X 0) (F.field (g 0)) (F.point y) :=
    (cov_point hρ hf hx (point_bounded hρ y)).deriv
  simp only [he,mul_add,integral_add h₁.integrable h₂.integrable,← h₁.value,← h₂.value]
  exact ⟨Integrable.add h₁.integrable h₂.integrable,cov_point hρ hf hx (field_bounded hρ hb hi)⟩

theorem outside_estimate (hρ : 0 < F.ρ) (hf : Curve f g) (hx : Tangent X D)
    {b : Point 2 → ℝ} (hb : Measurable b) (hi : Integrable b)
    {C : ℝ} (hc : ∀ y, b y ≠ 0 → |remote F f X y| ≤ C) :
    ∃ v, HasDerivAt (fun r => cov F (f r) (X r) (F.field b)) v 0 ∧
      |v| ≤ (∫ y, |b y|) * C := by
  refine ⟨_,(outside hρ hf hx hb hi).2,?_⟩
  rw [← integral_mul_const,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.abs.mul_const C) (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  by_cases hy : b y = 0
  · simp [hy]
  exact mul_le_mul_of_nonneg_left (hc y hy) (abs_nonneg _)

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
