module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel.Cut

/-! Increase the truncation under the normal mass functional.
The masked tables stay bounded by the original table at every stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel

open Network Network.Flow Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Spherical.Projection.Registration (Model)
open Atlas (Cell)
open Mixed (Graph)
open Pressure.Convolution (inventory lift project Symmetric reprice)
open Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Acceleration.Start
open Acceleration.Start.Global (atom)
open Acceleration.Start.Global.Seed (Located)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {a b θ : Wide} {r B α : ℝ}

set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024

local notation "Y" => Cell n
local notation "W" => Surface.State (Cell n) Unit M n
local notation "σ" => (1/(n:ℝ))

variable (A : Finset (Cell n)) (T : Table.Map (Surface.State (Cell n) Unit M n)) (b : Wide) (r : ℝ) (m : ℕ)

def mask (w : W) : ℝ :=
  if Surface.charge b w / M.price r w.2.val ≤ m then T w else 0

theorem mask_measurable : Measurable (mask T b r m) := by
  have hp : Measurable (fun w : W => M.price r w.2.val) :=
    (M.measurable_price r).comp (measurable_subtypeVal.comp measurable_snd)
  exact Measurable.ite (measurableSet_le ((Surface.charge_measurable b).div hp)
    measurable_const) (Table.measurable T) measurable_const

theorem mask_bound (w : W) : ‖mask T b r m w‖ ≤ ‖T‖ := by
  unfold mask
  split
  · exact Table.norm_eval_le _ _
  rw [norm_zero]
  exact norm_nonneg _

def limited : Table.Map W :=
  Table.ofBound _ (mask_measurable T b r m) _ (mask_bound T b r m)

theorem converge (x : N W) :
    Tendsto (fun m : ℕ => N.eval _ x (limited T b r m)) atTop (𝓝 (N.eval _ x T)) := by
  refine N.bounded_convergence x (C := ‖T‖)
    (fun m => (Table.norm_le (norm_nonneg T)).mpr (mask_bound T b r m)) ?_
  intro w
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (Surface.charge b w / M.price r w.2.val))] with m hm
  change T w = mask T b r m w
  rw [mask,ite_eq_left hm]

theorem compare {w : W} (hw : Located w) (he : w.1.seen = A) :
    N.eval _ (M.raw r w.2.val) (probe A T b r m) =
      N.eval _ (atom b w) (limited T b r m) := by
  subst A
  rw [probe_read,pack_eq,atom,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac,
    limited,Table.ofBound_apply,mask]
  unfold Located at hw
  simp only [hw,true_and]
  exact (mul_ite_zero (Surface.charge b w / M.price r w.2.val ≤ m)
    (Surface.charge b w) (T w)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel
end
