module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel.Recovery
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! At each depth use the quotient by permutation-invariant registered
tests. Closedness lets the actual bounded transfers act on it. -/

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

variable (M) (n)

def invisible : Submodule ℝ (N W) where
  carrier := {x | ∀ T, Stable T → N.eval _ x T = 0}
  add_mem' := by
    intro x y hx hy T ht
    rw [map_add,_root_.add_apply,hx T ht,hy T ht,add_zero]
  zero_mem' := by
    intro T _
    rw [map_zero]
    rfl
  smul_mem' := by
    intro c x hx T ht
    rw [map_smul,_root_.smul_apply,hx T ht,smul_zero]

instance closed_invisible : IsClosed (invisible M n : Set (N W)) := by
  change IsClosed {x : N W | ∀ T, Stable T → N.eval _ x T = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun T => isClosed_iInter fun _ =>
    isClosed_eq (((N.eval _).flip T).continuous) continuous_const

abbrev Datum := (N W) ⧸ invisible M n

def view : N W →L[ℝ] Datum M n :=
  (invisible M n).mkQL

variable {M n}

theorem view_eq {x y : N W} :
    view M n x = view M n y ↔ ∀ T, Stable T → N.eval _ x T = N.eval _ y T := by
  rw [← sub_eq_zero,← map_sub]
  have he : view M n (x-y) = 0 ↔ x-y ∈ invisible M n := Submodule.Quotient.mk_eq_zero _
  rw [he]
  change (∀ T, Stable T → N.eval _ (x-y) T = 0) ↔ _
  simp only [map_sub,_root_.sub_apply,sub_eq_zero]

theorem On.same {A : Finset Y} {x y : N W} (hx : On A x) (hy : On A y)
    (hn : 0 < n) (ha : M.loss ≤ a.val) (hb : a.val ≤ b.val)
    (he : project M r (release hn ha b r x) = project M r (release hn ha b r y)) :
    view M n x = view M n y :=
  view_eq.mpr fun _ ht => hx.transfer hn ha b r hb hy he ht

theorem same_release {x y : N W} (he : view M n x = view M n y)
    (hn : 0 < n) (ha : M.loss ≤ a.val) (hb : a.val ≤ b.val) (r : ℝ) :
    project M r (release hn ha b r x) = project M r (release hn ha b r y) := by
  refine (Convolution.project_eq M r).mpr fun T ht => ?_
  obtain ⟨S,hS,hs⟩ := release_stable hn ha b r hb T ht
  rw [hs,hs]
  exact view_eq.mp he S hS

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel
end
