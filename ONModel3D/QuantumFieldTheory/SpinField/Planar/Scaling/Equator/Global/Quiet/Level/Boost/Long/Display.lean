module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Station
import Mathlib.Tactic.Linarith

/-! The two charts see the same observation and the same global
condition. Only the clipping of the distant left side depends on
the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Real Set Metric Biarc Pivot
open Refined.Cell (Seam rim_inter rim_outside)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}
    {f : Frame} {c a s p m w r t x u e : ℝ} {Y : Set Space}

def added (c a s p m w r : ℝ) :=
  (profile (start c a s) (r+p) w m ∩ room c a s) \ closure (profile (start c a s) r w m)

def test (c a s p m w r : ℝ) :=
  spot r p w ∩ extend (added c a s p m w r)

theorem test_open (c a s p m w r : ℝ) : IsOpen (test c a s p m w r) :=
  (spot_open _ _ _).inter (extend_open (((profile_open _ _ _ _).inter (opened _ _ _)).sdiff
    isClosed_closure))

namespace Size

variable (h : Size c a s w p m)
include h

theorem trace (r : ℝ) : stereo ⁻¹' test c a s p m w r = added c a s p m w r :=
  extend_eq (h.observe _ _)

theorem rim_test (m₀ : Seamless (planeNet G.net)) (hr : Corner.Rotations G ξ) (r : ℝ) :
    Seam (planeNet G.net) (frontier (stereo ⁻¹' test c a s p m w r)) := by
  rw [h.trace]
  exact rim_outside m₀ (rim_inter m₀ (profile_rim m₀ hr _ _ _ _) (rim m₀ hr _ _ _ _))
    (profile_rim m₀ hr _ _ _ _)

theorem station (g : Site f (start c a s) r p w m t x u e) :
    Orbit.Turn.Station (patch (start c a s) r w m) (patch (clip (start c a s) r t) r w m)
      f (test c a s p m w r) t (1000*m) p (4*w) :=
  ⟨g.guide.anchor,g.short,g.area,h.sight g.guide g.height g.place g.depth inter_subset_left _ _,
    g.small,by linarith only [g.depth,g.small],fun _ => g.same,fun _ => g.start,
    fun _ => g.finish⟩

theorem total (ho : Guide f (axisX c) 0 1)
    (hr : r ∈ Ico (start c a s+10^7*p) (stop c a s))
    (z : ℂ) (hz : z ∈ (profile (start c a s) r w m ∩ ball (c:ℂ) (100*radius a s)) ∪
      (stereo ⁻¹' test c a s p m w r)) (hn : z ∉ Strong.Hinge.arc f 0) :
    z ∈ f.disk (radius a s/1000000) ∧ -w ≤ f.score 0 (stereo z) := by
  rw [h.trace] at hz
  rcases hz with hz | hz
  · exact h.whole ho (by linarith only [hr.2,h.small]) hz.1 hn
  exact h.whole ho (add_le_add_left hr.2.le _) hz.1.1 hn

end Size

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
