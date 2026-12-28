module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Finite

/-! The vacuum is approximated in norm by positive finite
angular trials at every sufficiently large window. -/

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

theorem plus_origin : Lp.posPart (Cross.Plane.embed origin) = Cross.Plane.embed origin := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_posPart (Cross.Plane.embed origin),Split.light_origin] with σ he hh
  change (0:ℝ) ≤ _ at hh
  rw [he,max_eq_left hh]

theorem positive_trials (h : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ f : Test (Patch n), (∀ x, 0 < f x) ∧ dist (vector h f) origin ≤ ε := by
  obtain ⟨G,hG⟩ := (Split.dense_trials h).exists_dist_lt origin he
  let F := Split.plus G.val
  have hF : DependsOn F (plane 0) := Split.plus_on G.property
  have ht : dist (trial h F) origin < ε := by
    have hl : LipschitzWith 1 (Lp.posPart : Cross.Space → Cross.Space) :=
      Lp.lipschitzWith_pos_part.lipschitzWith_compLp (max_eq_right le_rfl)
    have hb := hl.dist_le_mul (Cross.Plane.embed (trial h G.val)) (Cross.Plane.embed origin)
    rw [Split.trial_plus G.property,plus_origin,Cross.Plane.embed.dist_map,
      Cross.Plane.embed.dist_map,NNReal.coe_one,one_mul] at hb
    exact hb.trans_lt ((dist_comm ..).trans_lt hG)
  have hn := ((finite_trials (h := h) hF).dist (tendsto_const_nhds (x := origin)))
  filter_upwards [hn.eventually_le_const ht] with n hi
  exact ⟨finite F n,finite_pos (F := F) (fun _ => le_max_right ..) n,hi⟩

end Gibbs.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
