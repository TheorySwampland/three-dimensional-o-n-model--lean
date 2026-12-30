module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Axis.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fit the axial arc into a common family of transverse
charts. Both the clearance parameter and the number of marks
are fixed before applying the regional estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Axis

open Metric Set Biarc
open Strong.Hinge (arc axial arc_open Display axial_bound)
open Refined.Transverse (Crossing)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {a d l w : ℝ} {f : Frame} {Y : Set ℂ}

namespace Band

variable (h : Band a d)

def cut (ha : a ≠ 0) (f : Frame) : Crossing (arc (axial f) a) 0 d where
  radius := level d
  mid := h.mid
  margin := d/10
  thin := ⟨by linarith only [h.size],by linarith only [h.size]⟩
  C := 20
  pos := by norm_num
  points := points a (level d)
  on _ hz := h.radius hz
  near _ hz := h.near (frontier_height f hz)
  patch _ hz := (h.round ha f hz).patch (by have := h.size; positivity)

def chart (ha : a ≠ 0) (f : Frame) :
    Cut.Chart (arc (axial f) a) 0 d (1/100000) 2 where
  opened := arc_open _ _
  cross := h.cut ha f
  pos := by norm_num
  slope := by change 1000*(1/100000:ℝ)*(1+20) ≤ 1; norm_num
  margin := by change 1000*(1/100000)*d ≤ d/10; linarith only [h.size]
  count := count a _
  separated _ hz _ hw he := (show 100*(1/100000)*d ≤ d/2 by
    linarith only [h.size]).trans (h.separation hz hw he)
  circle _ hz := h.round ha f hz

end Band

theorem small (h : Display (axial f) a l w ((axial f).disk l) Y)
    (hl : l ∈ Ioc (0:ℝ) (1/200)) (hr : l ≤ d) :
    Y ⊆ closedBall 0 (d/4) := by
  intro z hz
  have hh := axial_bound f (by linarith only [hl.2] : l/1000000 ≤ 1) (h.localizes hz)
  exact mem_closedBall_zero_iff.mpr (by linarith only [hh,hr,hl.1])

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H}

def Curved (G : Ground H) (B : ℝ) : Prop :=
  ∀ (f : Frame) (a d : ℝ), Band a d → a ≠ 0 → ∀ Y : Set ℂ, IsOpen Y →
    Y ⊆ closedBall 0 (d/4) → Disjoint (arc (axial f) a) Y →
    let P := planeNet G.net (arc (axial f) a ∩ ball 0 d)
    SlitBound (planeNet G.net (ball 0 1)) G.vacuum P
      (join P (planeNet G.net (ball 0 d)).commutant) (planeNet G.net Y) B

theorem curved (m : Seamless (planeNet G.net)) (hc : Corner.Circles G)
    (h : Strong.Edge.Regional G) : ∃ B : ℝ, 1 ≤ B ∧ Curved G B := by
  obtain ⟨B,hB,hb⟩ := h (1/100000) (by norm_num) 2
  refine ⟨B,hB,?_⟩
  intro f a d hd ha Y ho hi hy
  exact hb _ _ _ (hd.chart ha f) _ _ ho hi hy isOpen_ball
    (Price.dual_disk m hc 0 one_pos) (ball_subset_ball (by linarith only [hd.small]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Axis
end
