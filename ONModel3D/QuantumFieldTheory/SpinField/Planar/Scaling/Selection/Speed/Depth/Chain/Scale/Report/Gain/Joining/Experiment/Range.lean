module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Tiling

/-! A central box covering the descendants of the requested translated
window suffices. All sites outside that box may use other readers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset MeasureTheory Reference
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (child combine iterate iterate_read push)
open UniqueCFT.Report (Law)
open StatisticalMechanics
open LayerBridge.Exterior (read)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B]
    {m i k ℓ : ℕ} {L R : Layout m} {H : Word B m → Law B}
    {r : Rows L B} {z : Site} {P : Sensor B 0 ℓ}

open Stress.Fixed.Construction.Mesh.Root.Block (tile)
open Joining.Shield.Layer (Pixel)

open Recovery.Layer.Band.Tree (index_iff)
open Recovery.Letter.Restart (Repeated)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_tile)
open Recovery.Layer.Band.Tree (child_mem)
open Seed.Extract (Plane)

def reach (m : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | i+1, n => reach m i (combine n m)

namespace Readers

variable (a : Readers R B) (σ₀ : SpinConfiguration 2) (K : ℕ → Site → Word B m → Law B)

omit [Nonempty B] in
theorem central {n : ℕ} (ha : ∀ x ∈ box (reach m i n), a.Agrees P x)
    (hz : z ∈ box n) : Rows.Central (a.rows σ₀ K) a.pins P i z := by
  induction i generalizing n z with
  | zero => exact a.placed σ₀ K (ha z hz)
  | succ i ih =>
    intro d
    refine ih (n := combine n m) ha ?_
    rw [← index_iff,mem_tile.mp (child_mem m z d)]
    exact hz

theorem plane (a : Readers (L.grow (k+1)) B) (hl : L.Separate) (hp : Repeated ℓ P.read)
    {u : Site} {n N : ℕ} (hr : ∀ j ∈ box N, u+j ∈ L.leaf)
    (hw : ∀ j ∈ box N, u+j ∈ box n)
    (ha : ∀ x ∈ box (reach m (k+1) n), a.Agrees P x)
    (H : Word B m → Law B) :
    Plane ((a.rows σ₀ K).top H) (Recovery.Layer.Band.Tree.iterate (fun _ => H) P k).output u N :=
  Rows.plane hl a.disjoint (a.reads σ₀ K) hp hr
    (fun j hj => a.central σ₀ K ha (hw j hj)) H

end Readers

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
