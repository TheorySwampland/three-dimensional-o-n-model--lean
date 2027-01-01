module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Special
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Rotation
import Mathlib.Tactic.Ring

/-! At an exterior configuration the first derivative of a primary
reduces the shifted special generator to translation and angular
slopes and one scalar coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior

open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT (axis inversion ScalarStressKernel)
open Stress.Insertion.Radial
open Stress.Geometry (radius_pos)
open Filter
open scoped Topology RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ} {n : ℕ}
    {w x : Config 2 n} {v : Space G Δ}

theorem expansion (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hv : Eigen G Δ d v) (hl : Lowest v) (l : Fin n → Fin 2) (hx : Good (image x))
    (a : Point 2) (i : Fin 3) :
    action Δ (value v l) x a i =
      2*d*a i * value v l x +
      2*(a 0 * twistDerivative (value v l) x i 0 +
        a 1 * twistDerivative (value v l) x i 1 +
        a 2 * twistDerivative (value v l) x i 2) +
      2*a i*(a 0 * translationDerivative (value v l) x 0 +
        a 1 * translationDerivative (value v l) x 1 +
        a 2 * translationDerivative (value v l) x 2) -
      radius a^2 * translationDerivative (value v l) x i := by
  rw [action,shifted_special,shifted_coefficient]
  simp only [map_add,map_sub,map_smul,smul_eq_mul,special_primary hc hl l hx,
    derivative_scale hc hb hv l hx,translationDerivative,twistDerivative]
  ring

theorem translation_read (hc : G.IsConformal (fun _ => Δ)) (v : Space G Δ)
    (l : Fin n → Fin 2) (hx : Good (image x)) (i : Fin 3) :
    translationDerivative (value v l) x i =
      Stress.Insertion.Radial.size Δ (image x) * ⟪v,K G Δ l (image x) i⟫ := by
  rw [translationDerivative,derivative_translation hc _ _ hx,neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior
end
