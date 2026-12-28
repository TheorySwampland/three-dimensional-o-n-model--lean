module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Fit

/-!
# Separated inner charge triples

The radius of the central box and the minimum separation of the
unlike charges are independent. This permits a pair of opposite
charges to be much closer than either is to the remaining point.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cluster

open Filter NonGaussian QFTInfra.Foundation Scaling.Collision
open Scaling.Collision.Odd
open Scaling.Collision.Ring (Stack Zone Gauge factor link spinUnit)
open NonGaussian.Harmonic.Spatial (point)
open scoped Topology
open Scaling.Collision.Replica


/-- One scale controls the support of all three charges. Another
controls the distances from each positive charge to the negative one. -/
structure Inner (n : ℕ) (δ u : ℝ) (p q v : Site) : Prop where
  pos : 0 < u
  small : u ≤ δ
  first : Inside n δ p
  second : Inside n δ q
  third : Inside n δ v
  left : u / 4 ≤ dist (point n p) (point n v)
  right : u / 4 ≤ dist (point n q) (point n v)

namespace Inner

variable {n : ℕ} {δ ε u : ℝ} {p q v w : Site} (h : Inner n δ u p q v)

include h

theorem swap : Inner n δ u q p v :=
  ⟨h.pos, h.small, h.second, h.first, h.third, h.right, h.left⟩

theorem mono (he : δ ≤ ε) : Inner n ε u p q v :=
  ⟨h.pos, h.small.trans he, h.first.mono he, h.second.mono he, h.third.mono he, h.left, h.right⟩

theorem clear : Clear n δ u [(true, p), (true, q)] [(true, v)] := by
  refine ⟨h.pos, h.small, ?_, ?_, ?_⟩ <;> simp [h.first, h.second, h.third, h.left, h.right]

theorem mixed : GateFit n δ u [(false, q)] [] [p] [v] := by
  refine ⟨⟨h.pos, h.small, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [Gate.pack, h.first, h.second, h.third, h.left]

theorem surplus : GateFit n δ u [(false, p), (false, q)] [] [] [v] := by
  refine ⟨⟨h.pos, h.small, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [Gate.pack, h.first, h.second, h.third]

theorem marked (hw : Between n δ w) (he : 16 * δ ≤ ε) :
    GateFit n ε u [(false, w)] [] [p, q] [v, w] := by
  have hs := hw.scale_le he
  have hd : u / 4 ≤ δ / 4 := div_le_div_of_nonneg_right h.small (by norm_num)
  refine ⟨⟨h.pos, h.small.trans hs, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [Gate.pack, hw.inside he, h.first.mono hs, h.second.mono hs, h.third.mono hs,
      h.left, h.right, hd.trans (hw.dist_inner h.first), hd.trans (hw.dist_inner h.second)]

theorem excess (hw : Between n δ w) (he : 16 * δ ≤ ε) :
    GateFit n ε u [(false, p), (false, q), (false, w)] [(false, v)] [] [w] := by
  have hs := hw.scale_le he
  have hd : u / 4 ≤ dist (point n w) (point n v) := by
    rw [dist_comm]
    exact (div_le_div_of_nonneg_right h.small (by norm_num : (0 : ℝ) ≤ 4)).trans
      (hw.dist_inner h.third)
  refine ⟨⟨h.pos, h.small.trans hs, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [Gate.pack, hw.inside he, h.first.mono hs, h.second.mono hs, h.third.mono hs,
      h.left, h.right, hd]

end Inner

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cluster
end
