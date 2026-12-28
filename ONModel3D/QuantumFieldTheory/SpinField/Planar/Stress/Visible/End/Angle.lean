module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Angle.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Pair

/-! A rotated finite representative has the expected derivative.
Differentiating the band agreement gives the same estimates for the
infinitesimal angular variation as for the original representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open Insertion.Radial (Space plane plane_add plane_deriv plane_zero plane_mulVec planeFrame
  plane_orthogonal turn turn_state Good state)
variable {ι : Type} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {i j : Fin 3} {n : ℕ} {f : Fin n → RealTest} {a : Block} {A : Table ι}

open Insertion.Radial (BoundedOrbit angularVelocity)

namespace Table

variable [Fintype ι] {v : Space G Δ} {p : ℝ}

theorem vector_angle (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (A : Table ι) (i j : Fin 3) :
    vector G Δ (A.angle i j) = ∑ k, A.coeff k • ∑ a,
      window G Δ (A.term k).l (angleLeg i j (A.term k).f a) := by
  simp only [vector, angle, Fintype.sum_sigma, Finset.smul_sum]
  rfl

theorem angle_deriv (hc : G.IsConformal (fun _ => Δ)) (hij : i ≠ j) (ha : A.valid) :
    HasDerivAt (fun θ => turn G Δ i j θ (vector G Δ A)) (vector G Δ (A.angle i j)) 0 := by
  rw [vector_angle]
  simp only [vector, map_sum, map_smul]
  exact HasDerivAt.fun_sum fun k _ =>
    (angle_window hc (ha k) hij (A.term k).l).fun_const_smul (A.coeff k)

theorem Represents.angle (ha : A.Represents G Δ p v)
    (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ) (hij : i ≠ j) :
    (A.angle i j).Represents G Δ p (angularVelocity G Δ i j v) :=
  ha.velocity hc ho hij (ha.valid.angle i j) (angle_deriv hc hij ha.valid)

theorem angle_pair_limit {κ : Type} [Fintype κ] {K : Kernel 2} {μ : FieldLaw 2}
    {u w : Space (magneticExtension K) Δ} {B : Table κ} (hl : MagneticLaw μ K Δ) (hp : 3 < p)
    (ha : A.Represents (magneticExtension K) Δ p u)
    (hb : B.Represents (magneticExtension K) Δ p w) (hij : i ≠ j) :
    Tendsto (fun r => ∫ φ, ((A.approx Δ r 0).angle i j).value φ *
      ((B.approx Δ r 0).invert Δ).value φ ∂μ.toMeasure)
      atBot (𝓝 ⟪w,angularVelocity (magneticExtension K) Δ i j u⟫_ℝ) := by
  simp_rw [angle_approx]
  exact pair_limit hl hp (ha.angle hl.conformal hl.orbit hij) hb

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
