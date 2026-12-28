module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Bound

/-! Against each continuous test, the finite readout has the
same action as the actual projection on a compressed finite trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Window

open Split (Mask Core Base Outer separate paste radial density rim trial readings actual)
open Cross.Plane (State value agrees)

variable {n : ℕ} (S : Mask h) (hn : h ≤ n)

variable (hh : 1 ≤ h) (g : Test (Patch n))

theorem discrepancy :
    value (signal S hn - actual hh (column S).project (vector h (compressed S hn g)))
      =ᵐ[vacuum] fun σ =>
        value (signal S hn) σ * (1 - value (vector h (compressed S hn g)) σ) := by
  let f := compressed S hn g
  let x := vector h (readout S hn * f)
  let y := signal S hn
  have hb : value x =ᵐ[vacuum] ⇑(observable (readout S hn)) * value (vector h f) :=
    Split.trial_mul (on_plane (readout S hn)) (observable f)
  rw [compressed_action]
  change value (y-x) =ᵐ[vacuum] _
  refine (agrees (y-x)).symm.trans ?_
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (Cross.Plane.embed y) (Cross.Plane.embed x),agrees y,agrees x,
    hb,signal_value S hn] with σ he hy hx hh hf
  rw [he,Pi.sub_apply,hy,hx,hh,Pi.mul_apply,← hf]
  rw [mul_sub,mul_one]

theorem error (H : Observable) :
    |⟪project0 H,signal S hn - (column S).reference hh⟫_ℝ| ≤
      (‖H‖ + ‖project0 H‖) * dist (vector h (compressed S hn g)) origin := by
  let T := actual hh (column S).project
  let x := vector h (compressed S hn g)
  have hd : ‖T x - T origin‖ ≤ dist x origin := by
    rw [← map_sub,dist_eq_norm]
    exact (T.le_of_opNorm_le (Split.norm_actual ..) _).trans_eq (one_mul _)
  have he := (abs_real_inner_le_norm (project0 H) (T x - T origin)).trans
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  have hf := bounded_test S hn H (discrepancy S hn hh g)
  change |⟪project0 H,signal S hn - T origin⟫_ℝ| ≤ _
  rw [← sub_add_sub_cancel (signal S hn) (T x) (T origin),inner_add_right,add_mul]
  exact (abs_add_le ..).trans (add_le_add hf he)

end Gibbs.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
