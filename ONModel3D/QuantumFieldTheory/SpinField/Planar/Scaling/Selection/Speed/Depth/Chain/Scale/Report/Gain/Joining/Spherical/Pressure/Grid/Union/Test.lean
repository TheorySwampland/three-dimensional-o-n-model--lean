module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union.Support

/-! Reduce equality of registered products to two charged atoms.
Forgetting a factor outside its assigned patch contributes zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union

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

open Relabel
open Pressure.Convolution (Pulls)
open Global.Seed (Program Placed)

open Spherical.Projection
open Spherical.Projection.Registration (pool_count pool_length pool_extent)
open Real (exp)

variable {c : Wide}

theorem pull_add {f g : N W → N W} (hf : Pulls f) (hg : Pulls g) :
    Pulls (fun x => f x + g x) := by
  intro T
  obtain ⟨S,hS⟩ := hf T
  obtain ⟨U,hU⟩ := hg T
  change ∀ x, N.eval _ (f x) T = N.eval _ x S at hS
  change ∀ x, N.eval _ (g x) T = N.eval _ x U at hU
  refine ⟨S+U,fun x => ?_⟩
  change N.eval _ (f x + g x) T = _
  rw [map_add,_root_.add_apply,hS,hU,map_add]

theorem by_pair {f g : N W → N W → N W}
    (hf : ∀ y, Pulls (fun x => f x y)) (hg : ∀ y, Pulls (fun x => g x y))
    (hf' : ∀ x, Pulls (f x)) (hg' : ∀ x, Pulls (g x)) (b c : Wide)
    (he : ∀ x y, view M n (f (atom b x) (atom c y)) =
      view M n (g (atom b x) (atom c y))) (x y : N W) :
    view M n (f x y) = view M n (g x y) :=
  by_atom (hf y) (hg y) b (fun u =>
    by_atom (hf' (atom b u)) (hg' (atom b u)) c (he u) y) x

theorem vanishes {f : N W → N W} (hf : Pulls f) (b : Wide) (he : ∀ w, f (atom b w) = 0)
    (x : N W) : f x = 0 := by
  apply N.ext
  intro T
  refine congrFun (Global.Bound.tested_atom (a := b) (hf T)
    (show Tested (fun _ : N W => N.eval _ (0 : N W) T) from ⟨0,fun z => ?_⟩) ?_) x
  · rw [map_zero,map_zero]
    rfl
  intro w
  rw [he]

namespace Region

variable (q : Region M n) (hab : a.val ≤ b.val) (hac : a.val ≤ c.val)
include hab hac

theorem outside_left {x : W} (hx : ¬Inside q.left x) (y : N W) :
    q.product a b c (atom b x) y = 0 :=
  vanishes (q.pull_right a b c _) c (fun w =>
    (q.product_atom hab hac x w).trans (ite_eq_right (fun h => hx h.1))) y

theorem outside_right {y : W} (hy : ¬Inside q.right y) (x : N W) :
    q.product a b c x (atom c y) = 0 :=
  vanishes (q.pull_left a b c _) b (fun w =>
    (q.product_atom hab hac w y).trans (ite_eq_right (fun h => hy h.2))) x

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Union
end
