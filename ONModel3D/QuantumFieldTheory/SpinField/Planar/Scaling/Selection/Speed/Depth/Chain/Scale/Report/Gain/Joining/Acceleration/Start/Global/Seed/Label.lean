module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Widen

/-! Retain the support label on each pooled initial graph and lift its exact price to the full spherical state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Projection.Registration
open Spherical.Projection.Registration.Arm (Anchor)
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic (N)
open Spherical.Projection.Footprint (realize SeedPair)
open Network.Flow.Slot (Mass Local)
open Mark (negative)
open Mark.Orbit (polarity push)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology
open Filter Finset

variable {κ : Type} {F : Frame κ} {M : Model F}
    {δ K u s : ℝ} {θ : Wide} (ht : M.loss ≤ θ.val)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000


variable {I Z : Type}
    (M) (n : ℕ) (y : Activation.Label I Z)
local notation "W" => Surface.State I Z M n
local notation "σ" => 1/(n:ℝ)
local notation "V" => M.Valid Cell.center (σ) (univ : Finset (Cell n))

def load : N Graph →L[ℝ] N W :=
  (N.reindex (Prod.mk y) (measurable_const.prodMk measurable_id)).comp
    (M.restrict Cell.center (σ) (univ : Finset (Cell n)))

theorem load_bound : ‖load M n y‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (N.norm_reindex_le _ _)).trans
      (M.restrict_bound ..))

theorem load_test (T : Table.Map W) :
    ∃ R : Table.Map Graph, ∀ x, N.eval _ (load M n y x) T = N.eval _ x R := by
  unfold load Model.restrict
  exact ⟨_,fun _ => rfl⟩

variable {M} {g : Graph}

theorem load_atom (hg : V g) :
    load M n y ((model ht).raw (σ) g) =
      Surface.charge θ ((y,⟨g,hg⟩) : W) • N.dirac (y,⟨g,hg⟩) := by
  let x : Surface.Chart M n := ⟨g,hg⟩
  change N.reindex (Prod.mk y) (measurable_const.prodMk measurable_id)
    ((model ht).restrict Cell.center (σ) (univ : Finset (Cell n))
      ((model ht).raw (σ) x.val)) = _
  rw [(model ht).restrict_raw Cell.center (σ) univ x]
  change N.reindex (Prod.mk y) (measurable_const.prodMk measurable_id)
    ((model ht).price (σ) g • N.dirac x) = _
  rw [map_smul,N.reindex_dirac]
  rfl

theorem load_value (T : Table.Map W) (hg : V g) :
    N.eval _ (load M n y ((model ht).raw (σ) g)) T =
      Surface.charge θ ((y,⟨g,hg⟩) : W) * T (y,⟨g,hg⟩) := by
  rw [load_atom ht n y hg,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
