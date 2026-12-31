module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Transport

/-! The radial action intertwines every separated magnetic window, before applying truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Symmetry

open Filter
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Letter.Packet.Field.Annulus.Symmetry (Internal factor)
open scoped Topology Classical
open Recovery.Letter.Restart.Symmetry (matrix matrix_point)
open Stress.Multiple.Expansion.Window
open Stress.Insertion.Radial (state)
open Stress.Shear.Net.Window (radial radial_eq)
open Uniqueness.Rank.Radial.Wall.Read (atom)
open Letter.Packet.Field.Annulus.Symmetry (positions positions_apply positions_preserving rotated test_apply)

variable (s : Data Q K Δ) (ho : Interaction.OrthogonalLaw Q)


def integrand (K : Kernel 2) (Δ : ℝ) (w : Word) (x : Config 2 w.n) :=
  (∏ i, w.f i (x i)) • state (magneticExtension K) Δ w.l x


theorem transport (g : Group3) (w : Word) (x : Config 2 w.n) :
    action s ho g (integrand K Δ w x) =
      factor g.2 w.l • integrand K Δ (rotated g w) (positions g.1 w.n x) := by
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
    action s ho g (w.vector (magneticExtension K) Δ) =
      factor g.2 w.l • (rotated g w).vector (magneticExtension K) Δ := by
  let T := (action s ho g).toContinuousLinearEquiv.toContinuousLinearMap
  have hi : Integrable (integrand K Δ w) := integrable s.conformal w.l w.valid
  change T (∫ x, integrand K Δ w x) =
    factor g.2 w.l • ∫ x, integrand K Δ (rotated g w) x
  rw [← T.integral_comp_comm hi]
  have he (x) : T (integrand K Δ w x) =
      factor g.2 w.l • integrand K Δ (rotated g w) (positions g.1 w.n x) := transport s ho g w x
  simp_rw [he]
  rw [integral_smul]
  exact congrArg (factor g.2 w.l • ·)
    ((positions_preserving g.1 w.n).integral_comp' (integrand K Δ (rotated g w)))

theorem action_radial (g : Group3) (w : Word) :
    action s ho g (radial K Δ (atom w).val) =
      factor g.2 w.l • radial K Δ (atom (rotated g w)).val := by
  rw [radial_eq s.conformal (show (atom w).val.valid from w.valid),
    radial_eq s.conformal (show (atom (rotated g w)).val.valid from (rotated g w).valid)]
  exact action_window s ho g w

end Symmetry

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
