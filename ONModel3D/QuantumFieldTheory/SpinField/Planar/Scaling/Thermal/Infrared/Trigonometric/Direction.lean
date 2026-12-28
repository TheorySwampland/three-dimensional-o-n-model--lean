module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Trigonometric.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Frame

/-! The coordinate-plane reading determines all pairs of directions
for an orthogonally covariant family of radial states. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Trigonometric

open QFTInfra.CFT QFTInfra.Foundation Stress Stress.Geometry Stress.Insertion
open Stress.Insertion.Radial MeasureTheory Real Matrix
open Dose.Neutral.Dipole (unitAxis axis_unit point_unit align complex_direction)
open Crossing.Mobius (point)
open scoped InnerProductSpace Topology

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p : ℝ}
    {F : Point 2 → Space G Δ} {W : Submodule ℝ (Space G Δ)}

def Equivariant (F : Point 2 → Space G Δ) : Prop :=
  ∀ Q : Tensor, Q.transpose * Q = 1 → ∀ x, radius x = 1 →
    Radial.spatial G Δ Q (F x) = F (Q.mulVec x)

theorem Equivariant.inner (h : Equivariant F) (hc : G.IsConformal (fun _ => Δ))
    {Q : Tensor} (hQ : Q.transpose * Q = 1) {x y : Point 2} (hx : radius x = 1)
    (hy : radius y = 1) : ⟪F (Q.mulVec x),F (Q.mulVec y)⟫_ℝ = ⟪F x,F y⟫_ℝ := by
  rw [← h _ hQ _ hx,← h _ hQ _ hy,spatial_inner hc hQ]

theorem dot_invariant {Q : Tensor} (hQ : Q.transpose * Q = 1) (x y : Point 2) :
    Q.mulVec x ⬝ᵥ Q.mulVec y = x ⬝ᵥ y := by
  rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,hQ,one_mulVec]

theorem arc_point {z : ℂ} (hz : ‖z‖ = 1) :
    plane 0 1 (-z.arg) unitAxis = point z := by
  have hc := Complex.norm_mul_cos_arg z
  have hs := Complex.norm_mul_sin_arg z
  rw [hz,one_mul] at hc hs
  funext i
  fin_cases i <;> simp [plane,unitAxis,axis,point,hc,hs]

theorem Equivariant.reading_point (h : Equivariant F) (hc : G.IsConformal (fun _ => Δ))
    {z : ℂ} (hz : ‖z‖ = 1) :
    ⟪F unitAxis,F (point z)⟫_ℝ = reading (F unitAxis) z.arg := by
  rw [← even hc,reading,turn,h _ (plane_orthogonal axis_distinct _) unitAxis axis_unit,
    plane_mulVec,arc_point hz,real_inner_comm]

theorem Equivariant.direction (h : Equivariant F) (hc : G.IsConformal (fun _ => Δ))
    {x y : Point 2} (hx : radius x = 1) (hy : radius y = 1) :
    ∃ t, x ⬝ᵥ y = cos t ∧ ⟪F x,F y⟫_ℝ = reading (F unitAxis) t := by
  obtain ⟨Q,hQ,hq,_⟩ := align (hx.trans axis_unit.symm)
  have hy' := (radius_mulVec hQ y).trans hy
  obtain ⟨z,U,hz,hU,hu,he⟩ := complex_direction hy'
  refine ⟨z.arg,?_,?_⟩
  · rw [← dot_invariant hQ,hq,← he]
    have hd := dot_invariant hU unitAxis (point z)
    rw [hu] at hd
    rw [hd]
    have hcos := Complex.norm_mul_cos_arg z
    rw [hz,one_mul] at hcos
    simp [unitAxis,axis,point,hcos]
  rw [← h.inner hc hQ hx hy,hq,← he]
  have hi := h.inner hc hU axis_unit (point_unit hz)
  rw [hu] at hi
  exact hi.trans (h.reading_point hc hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Trigonometric
end
