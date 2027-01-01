module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize the physical reflection in the given chart. Its action on every open subregion transports the exact exterior decomposition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer

open Set Metric Filter
open Corner (circle)
open Refined.Congruence (Transport ExactWindow)
open Refined.Cell (ExteriorExact envelope chartRadius)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped Topology Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {U : Motion H} {a : H} {p w : ℂ} {s b u r o δ i : ℝ}
    {A E : Set ℂ}

local notation "W" => placed (planeNet G.net) s
local notation "φ" => circle p r

def Action (G : Ground H) (s u : ℝ) (p : ℂ) (r : ℝ) (U : Motion H) : Prop :=
  U G.vacuum = G.vacuum ∧ ∀ E ⊆ envelope u, IsOpen E →
    placed (planeNet G.net) s (circle p r '' E) =
      conjugate U (placed (planeNet G.net) s E)

theorem scale_circle (hs : 0 < s) (p z : ℂ) (r : ℝ) :
    circle (s • p) (s*r) (s • z) = s • circle p r z := by
  rw [circle,circle,← smul_sub,Corner.flip_smul,smul_add,smul_smul,smul_smul]
  have he : (s*r)^2*s⁻¹ = s*r^2 := by field_simp
  rw [he]

namespace Distant

variable (h : Distant p w r b)
include h

theorem action (hs : 0 < s) (hu : u ∈ Ioo (1:ℝ) 2) (hv : U G.vacuum = G.vacuum)
    (hm : ∀ E, IsOpen E → s • p ∉ E → conjugate U (planeNet G.net E) =
      planeNet G.net (circle (s • p) (s*r) '' E)) : Action G s u p r U := by
  refine ⟨hv,fun E hi ho => ?_⟩
  have hp : s • p ∉ s • E := by
    rw [smul_mem_smul_set_iff₀ hs.ne']
    exact fun hz => by linarith only [h.pole,chart hu (hi hz)]
  change planeNet G.net (s • (φ '' E)) = conjugate U (planeNet G.net (s • E))
  rw [hm _ (ho.smul₀ hs.ne') hp]
  change planeNet G.net ((fun z : ℂ => s • z) '' (φ '' E)) =
    planeNet G.net (circle (s • p) (s*r) '' ((fun z : ℂ => s • z) '' E))
  simp only [image_image,scale_circle hs]

theorem closed (he : E ⊆ ball 0 4) :
    φ '' (A \ closure E) = φ '' A \ closure (φ '' E) := by
  have hv : Function.Involutive φ := Disk.circle_twice p h.pos
  rw [h.charted.closed E he,image_sdiff hv.injective]

theorem relocate (hm : Surface.State G a s) (hu : u ∈ Ioo (1:ℝ) 2)
    (hv : Action G s u p r U) (he : E ⊆ ball 0 4) (ho : IsOpen E)
    (hi : φ '' E ⊆ envelope u) (hd : ExteriorExact W (envelope u) E) :
    ExteriorExact W (envelope u) (φ '' E) := by
  have he' : E ⊆ envelope u := he.trans (ball_subset_ball (Cell.chart_large hu).le)
  have hf := transport hd (h.closed he) (hv.2 _ Subset.rfl isOpen_ball)
    (hv.2 _ he' ho) (hv.2 _ sdiff_subset (isOpen_ball.sdiff isClosed_closure))
  have hh := image_mono (f := φ) he'
  have h₀ : chartRadius u < dist (0:ℂ) p := by
    rw [dist_zero_left]
    unfold Cell.chartRadius
    linarith only [hu.2,h.pole]
  have h₁ := image_ball h.pos (Cell.chart_pos hu) h₀
  have hp := power_pos (Cell.chart_pos hu) h₀
  have hr : 0 < size p r 0 (chartRadius u) :=
    mul_pos (div_pos (sq_pos_of_pos h.pos) hp) (Cell.chart_pos hu)
  rw [envelope,h₁] at hf hh
  exact reframe hm.net hm.circles hm.scale hr (Cell.chart_pos hu) hh hi hf

end Distant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end
