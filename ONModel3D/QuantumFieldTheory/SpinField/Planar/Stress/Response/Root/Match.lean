module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Ordinary

/-! Exact matching of an ordinary report and its recentered local copy,
including the cell offset, public frame, private height and all six
velocity labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Mesh.Root (Nets)
open Scaling
open StatisticalMechanics.PhaseDiagram


variable {N : Nets} {b : Bool} {w : Nets.Sample} {a i : Site} {n : ℕ} {h M : ℝ}

theorem local_position (ν : Grid.Law) (W : Grid.Window) (hn : 0 < n)
    (hℓ : N.length b = n*h) (hi : i ∈ N.single w a b) (j : Grid.Net.Index N.k M) :
    let H := Grid.heights N.k N.D
    let t := N.cellRecord b a (w,i)
    (localTable ν W H N.k n h M a t).pos j =
      (mesh n).val • N.point w (b,i+j.val) := by
  intro H t
  have he : N.point w (b,i+j.val) =
      Grid.embed a + Grid.Net.center N.k (N.length b) t.1 t.2.1 j.val :=
    N.cellRecord_center b a w i hi j.val
  have hs : (mesh n).val * N.length b = h := by
    rw [hℓ, mesh_val hn, inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)]
  change h • Grid.turn t.2.1 (Grid.Net.relative N.k j.val) +
    (position (mesh n) a + (mesh n).val • Mesh.Root.offset t.1) = _
  rw [he, Grid.Net.center, smul_add, smul_add, smul_smul, hs,
    show position (mesh n) a = (mesh n).val • Grid.embed a from rfl]
  abel

theorem local_channel (ν : Grid.Law) (W : Grid.Window)
    (hℓ : N.length b = n*h) (hM : 1 ≤ M)
    (hi : i ∈ N.single w a b) (j : Grid.Net.Index N.k M)
    (d : Option Posterior.Axis) (c : Fin 2) (σ : SpinConfiguration 2) :
    let t := N.cellRecord b a (w,i)
    W.channel ν (Grid.Net.reach (n*h) M) N.k (n*h) t.2.1
      (Height.level N.k N.D t.2.2 j.val)
      (Grid.Net.center N.k (n*h) t.1 t.2.1 j.val) d c (Posterior.shift a σ) =
      channel N b w W ν (i+j.val) d c σ := by
  intro t
  let p := N.point w (b,i+j.val)
  let q := N.height w (b,i+j.val)
  have hg : t.2.1 = w.1 := N.cellRecord_group b a w i
  have hc : p - Grid.embed a = Grid.Net.center N.k (N.length b) t.1 t.2.1 j.val := by
    have he : p = Grid.embed a + Grid.Net.center N.k (N.length b) t.1 t.2.1 j.val :=
      N.cellRecord_center b a w i hi j.val
    rw [he, add_sub_cancel_left]
  have hs : q = Height.level N.k N.D t.2.2 j.val := N.cellRecord_height b a w i j.val
  have hm (v : Site) (hv : W.weight ν N.k (N.length b) w.1 q (p - Grid.embed a) d v ≠ 0) :
      v ∈ box (Grid.Net.reach (N.length b) M) := by
    rw [hc] at hv
    exact Grid.Net.weight_mem W ν N.hk (N.length_four b) hM t.1 t.2.1 j q d
      (by rwa [← hg] at hv)
  rw [← hℓ, ← hc, hg, ← hs]
  exact W.channel_translate (extent_covers W ν N.hk (N.length_four b) w.1 q p d) hm c σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
