module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Primary
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.PrimaryGram

/-! Lower a scalar of dimension three twice. The internal energy-one
gap makes its first lowering a primary vector of dimension two. Its
null divergence then kills the whole first lowering. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Filter QFTInfra.Foundation QFTInfra.CFT
open Stress (Tensor)
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (Internal)
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {x : Space G Δ}

theorem invariant_test (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hx : Eigen G Δ 3 x) (hs : ∀ B : Tensor, B.transpose * B = 1 → spatial G Δ B x = x)
    (i j : Fin 3) (f : Raw) : ⟪x,M₀ G Δ i j f⟫_ℝ = 0 := by
  by_cases h : i = j
  · subst j
    rw [Stress.Insertion.Radial.diagonal_zero,inner_zero_right]
  have hu := transverse_bound hc hb
  have hv : angularVelocity G Δ i j x = 0 :=
    (velocity_deriv hc hb hu h hx.band).unique ((hasDerivAt_const (0:ℝ) x).congr_of_eventuallyEq
      (.of_forall fun t => hs _ (plane_orthogonal h t)))
  have he := velocity_tangent hc hb hu h hx.band f
  rw [hv,inner_zero_left] at he
  exact neg_eq_zero.mp he.symm

theorem lowest_of_scalar (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hgap : ∀ v : Space G Δ, Eigen G Δ 1 v → Internal v → v = 0)
    (hx : Eigen G Δ 3 x) (hi : Internal x)
    (hs : ∀ B : Tensor, B.transpose * B = 1 → spatial G Δ B x = x) :
    Lowest x := by
  choose q _ hl using fun i => band_lowers hc hb hx.band i
  have hq (i) : Eigen G Δ 2 (q i) := by
    simpa only [show (3:ℝ) - 1 = 2 by norm_num] using (hl i).eigen hc hb hx
  have hp (i) : Lowest (q i) := by
    intro j f
    obtain ⟨z,_,hz⟩ := band_lowers hc hb (hq i).band j
    have hd : Eigen G Δ 1 z := by
      simpa only [show (2:ℝ)-1 = 1 by norm_num] using hz.eigen hc hb (hq i)
    have h₀ := hgap z hd ((hi.lowered hc (hl i)).lowered hc hz)
    rw [← hz f,h₀,inner_zero_left]
  refine lowest_of_vector hc hb hx ⟨?_,?_,?_⟩ hl
  · intro n l y hy i
    have he := (hq i).weak hc hb (raw (hy.word l))
    rw [D₀,lin_raw,lift_raw,vector_eq_state] at he
    exact he
  · intro n l y hy i j
    have he := hp i j (raw (hy.word l))
    rw [P₀,lin_raw] at he
    exact he
  intro n l y hy a i j
  exact rotation_of_lowering hc hs hl l hy a i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
