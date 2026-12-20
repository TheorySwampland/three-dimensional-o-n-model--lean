module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.AxisCovariance

/-! Separate the constant and axial parts of each marked linear
observable. The covariance keeps precisely the product of the slopes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open MeasureTheory

namespace EasyPlane

variable {V E : Type} [Fintype V] [Fintype E] (G : EasyPlane V E) (w : V → Profile)

theorem raw_affine (p a : ℝ) (i : V) :
    G.raw w (fun ω => p + a * axis (ω i)) =
      p * (∫ ω, G.weight ω ∂productLaw w) + a * G.raw w (fun ω => axis (ω i)) := by
  have hi : Continuous (fun ω : V → Rotor => a * axis (ω i)) :=
    continuous_const.mul (continuous_axis.comp (continuous_apply i))
  rw [raw_add _ _ continuous_const hi,raw_const,raw_scale]

theorem raw_affine_pair (p q a b : ℝ) (i j : V) :
    G.raw w (fun ω => (p + a*axis (ω i)) * (q + b*axis (ω j))) =
      p*q * (∫ ω, G.weight ω ∂productLaw w) +
      a*q * G.raw w (fun ω => axis (ω i)) + p*b * G.raw w (fun ω => axis (ω j)) +
      a*b * G.raw w (fun ω => axis (ω i) * axis (ω j)) := by
  have he (x y : ℝ) : (p+a*x)*(q+b*y) = p*q + a*q*x + p*b*y + a*b*(x*y) := by ring
  have hi : Continuous (fun ω : V → Rotor => axis (ω i)) := continuous_axis.comp (continuous_apply i)
  have hj : Continuous (fun ω : V → Rotor => axis (ω j)) := continuous_axis.comp (continuous_apply j)
  simp_rw [he]
  rw [raw_add _ _ (by fun_prop) (by fun_prop),raw_add _ _ (by fun_prop) (by fun_prop),
    raw_add _ _ (by fun_prop) (by fun_prop),raw_const,raw_scale,raw_scale,raw_scale]

theorem affine_covariance (p q a b : ℝ) (i j : V) :
    |G.raw w (fun ω => (p+a*axis (ω i)) * (q+b*axis (ω j))) * (∫ ω, G.weight ω ∂productLaw w) -
      G.raw w (fun ω => p+a*axis (ω i)) * G.raw w (fun ω => q+b*axis (ω j))| ≤
      |a| * |b| * G.raw w (fun ω => planeX (ω i) * planeX (ω j)) *
        (∫ ω, G.weight ω ∂productLaw w) := by
  rw [raw_affine_pair,raw_affine,raw_affine]
  let Z := ∫ ω, G.weight ω ∂productLaw w
  let U := G.raw w (fun ω => axis (ω i))
  let V' := G.raw w (fun ω => axis (ω j))
  let P := G.raw w (fun ω => axis (ω i) * axis (ω j))
  have he : (p*q*Z + a*q*U + p*b*V' + a*b*P)*Z - (p*Z + a*U)*(q*Z + b*V') =
      (a*b) * (P*Z - U*V') := by ring
  rw [he,abs_mul,abs_mul a,mul_assoc (|a| * |b|)]
  exact mul_le_mul_of_nonneg_left (G.axis_covariance w i j) (by positivity)

end EasyPlane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
