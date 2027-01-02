module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel.Truncate

/-! Transport one labelled measure to its physical graph at the
terminal price. Every symmetric terminal test pulls back to a
permutation-invariant table on the input level. -/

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

def release : N W →L[ℝ] N Graph :=
  (reprice M (Reading.step_pos hn) r).comp ((erase M n a ha).comp (Global.lower a b))

theorem release_pulls : Pulls (release hn ha b r) :=
  (Convolution.reprice_pull M (Reading.step_pos hn) r).comp
    ((erase_pulls ha).comp (show Pulls (Global.lower a b : N W →L[ℝ] N W) from by
      intro T
      unfold Global.lower
      exact ⟨_,fun _ => rfl⟩))

theorem release_atom (hb : a.val ≤ b.val) (w : W) :
    release hn ha b r (atom b w) = M.raw r w.2.val := by
  rw [release,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,Global.lower_atom hb,
    atom,erase_raw,Convolution.reprice_raw]

theorem release_stable (hb : a.val ≤ b.val) (T : Table.Map Graph) (ht : Symmetric M r T) :
    ∃ S : Table.Map W, Stable S ∧ ∀ x, N.eval _ (release hn ha b r x) T = N.eval _ x S := by
  obtain ⟨S,hS⟩ := release_pulls hn ha b r T
  change ∀ x, N.eval _ (release hn ha b r x) T = N.eval _ x S at hS
  refine ⟨S,?_,hS⟩
  intro x y _ _ _ he
  have h := ht _ _ he
  rw [← release_atom hn ha b r hb x,← release_atom hn ha b r hb y,hS,hS] at h
  simp only [atom,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac,Surface.charge,
    price he] at h
  exact mul_left_cancel₀ (Surface.charge_pos b y).ne' h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel
end
