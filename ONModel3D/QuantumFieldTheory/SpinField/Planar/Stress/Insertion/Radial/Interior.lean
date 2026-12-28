module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Prim
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! A compressed rotation derivative is a difference of products of
bounded translation operators. This directly gives the norm derivative
on every finite energy band. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t p d : ℝ} {i j : Fin 3}
    {x y : Space G Δ}

def angularVelocity (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (i j : Fin 3) (x : Space G Δ) : Space G Δ :=
  deriv (fun θ => turn G Δ i j θ x) 0

def interior (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (ht : UnitRadius t)
    (i j : Fin 3) (x : Space G Δ) : Space G Δ :=
  (1/2 : ℝ) •
    (ContinuousLinearMap.adjoint (raised G Δ ht j) (raised G Δ ht i x) -
     ContinuousLinearMap.adjoint (lowered G Δ ht i) (lowered G Δ ht j x))

theorem interior_inner (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (ht : UnitRadius t) (i j : Fin 3) (x y : Space G Δ) :
    ⟪interior G Δ ht i j x,y⟫_ℝ = (1/2:ℝ) *
      (⟪raised G Δ ht i x,raised G Δ ht j y⟫_ℝ -
       ⟪lowered G Δ ht j x,lowered G Δ ht i y⟫_ℝ) := by
  rw [interior,real_inner_smul_left,inner_sub_left,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]

theorem interior_tangent (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (ht : Regular t) (h : i ≠ j) (x : Space G Δ) :
    Tangent i j (flow G Δ (t*t) x) (interior G Δ ht.radius i j x) := by
  intro p
  rw [interior_inner,raised_lift hc hb hu ht,lowered_lift hc hb hu ht,
    gram_first hc hb hu ht, ite_eq_right h, zero_mul,add_zero,M₀_flow hc hb ht.radius h]
  have he : ⟪extend (S G Δ t) x, flow G Δ t (M₀ G Δ i j p)⟫_ℝ =
      ⟪flow G Δ (t*t) x,M₀ G Δ i j p⟫_ℝ := by
    rw [← flow_mul hc hb ht.radius ht.radius,flow_symm hc hb ht.radius]
    rfl
  rw [he]
  ring

theorem velocity_tangent (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (h : i ≠ j) (hx : x ∈ Band G Δ p) :
    Tangent i j x (angularVelocity G Δ i j x) := by
  obtain ⟨r,hr⟩ := exists_regular
  obtain ⟨u,_,rfl,_⟩ := band_restore hc hb hx (hr.radius.mul hr.radius)
  have he := interior_tangent hc hb hu hr h u
  rw [angularVelocity,(he.derivative hc h).deriv]
  exact he

theorem velocity_deriv (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (h : i ≠ j) (hx : x ∈ Band G Δ p) :
    HasDerivAt (fun θ => turn G Δ i j θ x) (angularVelocity G Δ i j x) 0 :=
  (velocity_tangent hc hb hu h hx).derivative hc h

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
