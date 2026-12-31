module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Kernel

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Experiment

/-! Calibrated kernels in finite trials may depend on position. Merge them
on a fixed interval before passing to the homogeneous limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Finset Filter Reference Carrier
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent combine group)
open Carrier.Balance (batch weave tape tape_mean)
open scoped Classical Topology

variable {B : Type} [Fintype B] {m i k N : ℕ}

variable {ι : Type} {l : Filter ι} {e : ι → Experiment B m} {K : ℕ → Word B m → Law B}

theorem Prepared.spatial_limit (h : Prepared l e K) (i k : ℕ) (z : Site)
    (u : Word B (extent m k)) (y : B) :
    Tendsto (fun j => (spatial (e j).rules i k z u).mass y) l
      (𝓝 ((stack K i k u).mass y)) := by
  induction k generalizing z y with
  | zero => exact h.tendsto i z u y
  | succ k ih =>
    let u' := group B m (extent m k) u
    refine tendsto_finsetSum univ fun v _ => Tendsto.mul ?_ (h.tendsto (i+k+1) z v y)
    exact tendsto_finsetProd univ fun a _ =>
      ih (Recovery.Layer.Band.Tree.child m z a) (u' a) (v a)

theorem Prepared.update_limit (h : Prepared l e K) (i k : ℕ)
    (x : Word (Word B (extent m k)) N) (y : Word B N) :
    Tendsto (fun j => (update (e j).rules i k x).mass y) l
      (𝓝 ((batch (stack K i k) x).mass y)) :=
  tendsto_finsetProd univ fun z _ => h.spatial_limit i k z.val (x z) (y z)

theorem Prepared.test_limit (h : Prepared l e K) (i k : ℕ)
    (x : Word (Word B (extent m k)) N) (f : Word B N → ℝ) :
    Tendsto (fun j => (update (e j).rules i k x).mean f) l
      (𝓝 ((batch (stack K i k) x).mean f)) :=
  tendsto_finsetSum univ fun y _ => (h.update_limit i k x y).mul_const (f y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
