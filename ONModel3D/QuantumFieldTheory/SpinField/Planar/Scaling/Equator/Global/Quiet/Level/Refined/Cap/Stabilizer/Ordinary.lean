module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Radius.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Stream
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Mesh.Gap
public import UniqueCFT.Entropy.Loop.Quarter
import Mathlib.Tactic.Linarith

/-! The ordinary information bounds hold on compact scalar tests as well as on the measured state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer

open Set Metric Filter
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Congruence (Scene)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x y Ω : H} {z : ℂ} {u s r b : ℝ}

local notation "M" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

open UniqueCFT.Entropy.Sweep
open Physical (north south thickness core hull)
open Refined.Cell (envelope chartRadius)
variable [TopologicalSpace.SeparableSpace H]

theorem quarter (g : OnDisk G x) (h : Surface.State G y s) (hR : Read.Dyadic.Regional G)
    (hx : ‖x‖ = 1) (hu : u ∈ Ioo (1:ℝ) 2) :
    FiniteInfo x (W (north u)) (W (south u)) := by
  let r := thickness u
  have ht : r < 1/2 := (Strong.thickness_bounds hu).2
  have he : (1-r)+r = 1 := sub_add_cancel 1 r
  have hd : 0 < (1-r)+r := by rw [he]; exact zero_lt_one
  have hr : r ≤ 2*(1-r) := by linarith only [ht]
  have hn : north u = loopQuarter (1-r) r 1 := by
    rw [north,Physical.arc,ArcLoop.region,loopQuarter,he,ArcLoop.path₀ zero_lt_one]
  have hs : south u = loopQuarter (1-r) r (-1) := by
    rw [south,Physical.arc,ArcLoop.region,loopQuarter,he,ArcLoop.path₂ zero_lt_one]
  rw [hn,hs]
  have hi := LoopQuarter.inside hd hr
  have ho := LoopQuarter.outside hd hr
  have hh := g.pair h hR (LoopQuarter.center ((1-r)+r))
    (mul_pos (by norm_num : (0:ℝ) < 43/10) hd)
    (lt_add_of_pos_right _ (div_pos hd (by norm_num : (0:ℝ) < 40)))
  have m := (h.net.placed h.scale).planar
  exact hh.mono hx (m.isotone hi) (m.locality ho)

theorem ordinary (g : OnDisk G x) (h : Surface.State G y s) (hR : Read.Dyadic.Regional G)
    (hx : ‖x‖ = 1) (hu : u ∈ Ioo (1:ℝ) 2)
    (ho : Reading.Ordinary W y G.vacuum u) :
    Reading.Ordinary W x G.vacuum u := by
  have h₁ := Physical.core_pos hu
  have h₂ := Physical.hull_pos hu
  have he : 1-thickness u < 1+thickness u := by linarith only [(Strong.thickness_bounds hu).1]
  exact ⟨⟨g.outside h hR hx h₂ isOpen_ball (Cell.hull_inside hu),ho.chart.2⟩,
    g.pair h hR 0 h₁ he,ho.ring_vacuum,quarter g h hR hx hu,ho.quarter_vacuum⟩

structure ReadingAt (G : Ground H) (x : H) (s u : ℝ) : Prop where
  scene : Scene G x s u
  disks : OnDisk G x

theorem at_disk (g : OnDisk G x) (h : Surface.State G y s) (hR : Read.Dyadic.Regional G)
    (hx : ‖x‖ = 1) (hΩ : ‖G.vacuum‖ = 1) (hu : u ∈ Ioo (1:ℝ) 2)
    (ho : Reading.Ordinary W y G.vacuum u) (hd : Dyadic.Decay W x G.vacuum) :
    ReadingAt G x s u :=
  ⟨⟨g.state h hR,hu,hx,hΩ,ordinary g h hR hx hu ho,hd⟩,g⟩

theorem ReadingAt.domain (h : ReadingAt G x s u) (hR : Read.Dyadic.Regional G)
    {A : Set ℂ} (ha : Cap.Window u A) (he : Target W u z b)
    (hc : closure (ball z b) ⊆ A) (hx : Congruence.ExactWindow W u A (ball z b)) :
    Domain W x G.vacuum u A (ball z b) := by
  have hs : ball z b ⊆ ball (0:ℂ) 2 := he.inside.trans (ball_subset_ball (Cell.hull_small he.ratio).le)
  have hΩ := h.scene.vacuum
  have ht := h.scene.state
  exact ⟨ha,⟨isOpen_ball,subset_closure.trans (hc.trans ha.inside),
    Transverse.Circles.ball z he.positive⟩,hs,hx,
    h.disks.outside ht hR h.scene.unit he.positive ha.open_set hc,
    (vacuum hΩ).outside ht hR hΩ he.positive ha.open_set hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end
