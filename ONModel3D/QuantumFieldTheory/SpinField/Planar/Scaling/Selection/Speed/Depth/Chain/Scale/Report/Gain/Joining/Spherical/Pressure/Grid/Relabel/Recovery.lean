module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel.Release

/-! Recover every invariant test of two actual rows from equality
at one terminal price. The truncation occurs only in the tests. -/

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

open Pressure.Convolution (Pulls)
open Pressure.Convolution.Raw.Surface (erase_pulls erase_raw)

variable (hn : 0 < n) (ha : M.loss ≤ a.val) (b : Wide) (r : ℝ)

variable {A : Finset (Cell n)} {x y : N (Surface.State (Cell n) Unit M n)} (hb : a.val ≤ b.val)

include hb in
theorem On.recover (hx : On A x) (T : Table.Map W) (m : ℕ) :
    N.eval _ (release hn ha b r x) (probe A T b r m) =
      N.eval _ x (limited T b r m) := by
  obtain ⟨S,hS⟩ := release_pulls hn ha b r (probe A T b r m)
  change ∀ z, N.eval _ (release hn ha b r z) (probe A T b r m) = N.eval _ z S at hS
  rw [hS]
  refine hx.congr fun w hw he => ?_
  have hu := compare A T b r m hw he
  rw [← release_atom hn ha b r hb w,hS] at hu
  simp only [atom,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac] at hu
  exact mul_left_cancel₀ (Surface.charge_pos b w).ne' hu

include hb in
theorem On.transfer (hx : On A x) (hy : On A y)
    (he : project M r (release hn ha b r x) = project M r (release hn ha b r y))
    {T : Table.Map W} (ht : Stable T) : N.eval _ x T = N.eval _ y T := by
  refine tendsto_nhds_unique (converge T b r x)
    ((converge T b r y).congr' (.of_forall fun m => ?_))
  exact (hy.recover hn ha b r hb T m).symm.trans
    (((Convolution.project_eq M r).mp he _ (ht.probe_symmetric A b r m)).symm.trans
      (hx.recover hn ha b r hb T m))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel
end
