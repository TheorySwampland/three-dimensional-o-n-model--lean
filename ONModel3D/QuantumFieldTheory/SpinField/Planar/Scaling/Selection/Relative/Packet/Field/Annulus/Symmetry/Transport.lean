module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Volume
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Move a separated window through the signed radial
representation by changing variables in its Bochner integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry

open Critical MeasureTheory Filter Stress
open QFTInfra.Foundation (Point Config)
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ : ℝ}

open Recovery.Letter.Restart.Symmetry (point point_linear point_linear_apply matrix matrix_point)
open Stress.Multiple.Expansion.Window
open Meet.Restart.Tagged
open Stress.Insertion.Radial (state)
open Stress.Shear.Net.Window (radial radial_eq)
open Uniqueness.Rank.Radial.Wall.Read (atom)

def integrand (Q : FieldLaw 2) (Δ : ℝ) (w : Word) (x : Config 2 w.n) :=
  (∏ i, w.f i (x i)) • state (magneticExtension (normalizedKernel Q)) Δ w.l x

variable (s : Field.Radial.System Q Δ) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))

theorem transport (g : Group3) (w : Word) (x : Config 2 w.n) :
    action s ho g (integrand Q Δ w x) =
      factor g.2 w.l • integrand Q Δ (rotated g w) (positions g.1 w.n x) := by
  have he : (∏ i : Fin w.n, (rotated g w).f i (positions g.1 w.n x i)) = ∏ i, w.f i (x i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [positions_apply,Function.comp_apply,matrix_point]
    exact test_apply g.1 (w.f i) _
  unfold integrand
  erw [he,positions_apply,map_smul]
  by_cases hz : (∏ i, w.f i (x i)) = 0
  · rw [hz,zero_smul,zero_smul,smul_zero]
  have hx := w.valid.good (x := x) (fun i =>
    subset_tsupport _ (Finset.prod_ne_zero_iff.mp hz i (Finset.mem_univ _)))
  rw [action_state s ho _ _ hx]
  exact smul_comm _ _ _

theorem action_window (g : Group3) (w : Word) :
    action s ho g (w.vector (magneticExtension (normalizedKernel Q)) Δ) =
      factor g.2 w.l • (rotated g w).vector (magneticExtension (normalizedKernel Q)) Δ := by
  let T := (action s ho g).toContinuousLinearEquiv.toContinuousLinearMap
  have hi : Integrable (integrand Q Δ w) := integrable s.geometry.conformal w.l w.valid
  change T (∫ x, integrand Q Δ w x) =
    factor g.2 w.l • ∫ x, integrand Q Δ (rotated g w) x
  rw [← T.integral_comp_comm hi]
  have he (x) : T (integrand Q Δ w x) =
      factor g.2 w.l • integrand Q Δ (rotated g w) (positions g.1 w.n x) := transport s ho g w x
  simp_rw [he]
  rw [integral_smul]
  exact congrArg (factor g.2 w.l • ·)
    ((positions_preserving g.1 w.n).integral_comp' (integrand Q Δ (rotated g w)))

theorem action_radial (g : Group3) (w : Word) :
    action s ho g (radial (normalizedKernel Q) Δ (atom w).val) =
      factor g.2 w.l • radial (normalizedKernel Q) Δ (atom (rotated g w)).val := by
  rw [radial_eq s.geometry.conformal (show (atom w).val.valid from w.valid),
    radial_eq s.geometry.conformal (show (atom (rotated g w)).val.valid from (rotated g w).valid)]
  exact action_window s ho g w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry
end
