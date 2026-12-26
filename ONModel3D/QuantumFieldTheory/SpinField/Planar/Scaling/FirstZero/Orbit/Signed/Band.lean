module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Band

/-! The remote block is drawn at the same stage as the probe. Once
the sites lie in their prescribed windows, all folded words remain in
the enlarged band with the required opposite-sign separation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Signed

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage mesh_limit smooth_spot spot)
open NonGaussian.Harmonic.Spatial (point)
open Projection (probeSites Sites band sites_region)
open Replica.Free (Legs)
open Pole (remote)

theorem probe_clear (U : Tail) (W : Peak.Windows) {R δ : ℝ} (hr : 10 ≤ R) (hδ : 0 < δ) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs}, Sites W a.2 δ P N →
      ∀ L : Legs, (∀ i ∈ L, i.2 ∈ (spot (remote R) a).support) →
      Coupled.Clear (band W R hδ) a.2 P (N ++ L) := by
  filter_upwards [(mesh_limit.mono_left (cluster_le U)).eventually (sites_region W),
    ((smooth_spot (remote R)).mono (cluster_le U)).located _ W.pos] with a hw hl P N h L hL
  have inside (i : Site) (hi : i ∈ probeSites W a.2) :
      point a.2 i ∈ (band W R hδ).set := by
    have hd : dist (point a.2 i) W.g ≤ 2*W.r := hw i hi
    exact Or.inl (Metric.mem_closedBall.mpr (by linarith only [hd,W.pos]))
  refine ⟨fun i hi => inside _ (h.pos i hi), ?_, ?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact inside _ (h.neg j hj)
    exact Or.inr (Metric.mem_closedBall.mpr
      (by linarith only [hl j.2 (hL j hj), W.pos]))
  · intro i hi j hj he
    change min W.r δ / 4 ≤ dist (point a.2 i.2) (point a.2 j.2)
    rcases List.mem_append.mp hj with hj | hj
    · linarith only [h.sep i hi j hj he, min_le_right W.r δ, hδ]
    have hn := (W.safe _ (Or.inr (hw _ (h.pos i hi)))).2.2
    have ht := dist_triangle4 0 (point a.2 i.2) (point a.2 j.2) (remote R)
    rw [dist_zero_left, dist_zero_left] at ht
    linarith only [ht, Pole.le_remote R, hr, W.small, hn, hl j.2 (hL j hj), min_le_left W.r δ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Signed
