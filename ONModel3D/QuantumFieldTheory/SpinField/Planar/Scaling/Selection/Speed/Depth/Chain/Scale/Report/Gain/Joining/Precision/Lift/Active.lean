module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Title
import Mathlib.Tactic.Linarith

/-! A shifted object is needed only by the parents in its registered
title. For a short object this uses the interior margin of the active
word, not the whole block containing the object. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift

open Finset Carrier
open Recovery.Layer.Band.Tree (child)
open Stress.Fixed.Construction.Mesh.Root.Block (center width)
open Acceleration.Register (title reads Geometry)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open scoped Classical

variable {m k : ℕ} {H r u δ : ℝ} {X Y : Finset Site} {y : Site}

theorem active_title (h : Count.Connected H X) (hH : 0 ≤ H)
    (hk : k ≤ m) (hl : 54*H ≤ k) {d : ↥(box m)} (hd : d.val ∈ box (m-k))
    (hx : child m y d ∈ X) : y ∈ title m X := by
  refine reads h hH hx ?_
  have h₀ := Critical.mem_box_norm.mp hd
  rw [Nat.cast_sub hk] at h₀
  rw [dist_eq_norm,child,Stress.Fixed.Construction.Mesh.Root.Block.center,zero_add,add_sub_cancel_left]
  linarith only [h₀,hl]

theorem active_margin (h : Geometry m H r u δ) (hk : δ * width m ≤ k) :
    54 * H ≤ k :=
  (le_add_of_nonneg_right (div_nonneg h.radius h.step.le)).trans (h.large.trans hk)

variable {B : Type} [Fintype B] {K : Site → Word B m → Law B}

def kernels (K : Site → Word B m → Law B) (Y : Finset Site) (x : Site → B) :=
  Law.array fun z : ↥Y => K z.val (x ∘ child m z.val)

theorem ignores (h : Count.Connected H X) (hH : 0 ≤ H)
    (hk : k ≤ m) (hl : 54*H ≤ k) (hc : Spin.Central m k K)
    (hy : Disjoint Y (title m X)) {x z : Site → B} (he : ∀ i ∉ X, x i = z i) :
    kernels K Y x = kernels K Y z := by
  unfold kernels
  apply congrArg Law.array
  funext j
  apply hc
  intro d hd
  exact he _ (fun hx => disjoint_left.mp hy j.property (active_title h hH hk hl hd hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
