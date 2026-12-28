module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Avoidance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Cross
import Mathlib.Tactic.Linarith

/-! Apply the unpinned transit test to the concrete sample, including
when the sampled gap is a smaller interval inside the test gap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan

open Filter StatisticalMechanics MeasureTheory Scale
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open NonGaussian (betaChi)
open Bridge.Mesh (Transit)

variable {ν : State} {α : ℝ} {J : ℕ}

theorem passage (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (a : Reserve α J) (K m : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ {R i : ℕ} {D P Λ : Finset Site} {c : Site}
      (t : Grid ν R N) (g : Gap c R D) (G : Gap c R P) (T : Finset (Site × Site)),
      t.α = α → t.β = a.β → t.J = J → t.r = 2^i →
      T.card ≤ m → 1/g.width ≤ N^a.γ → G.low ≤ g.low → g.high ≤ G.high →
      move c (box (2*R)) ⊆ Λ → Transit ν g Λ N a.η K →
      Bridge.Mean ν (t.law (t.U g (T.biUnion rect))) G.left.band G.right.band
        (fun ω => T.biUnion rect ∪ t.A (t.U g (T.biUnion rect)) ω) Λ R (2/N^K) := by
  filter_upwards [Geometry.exponential a.cost K,
    Bridge.Mesh.crosses hν ht a.time a.distance (by linarith only [a.small])
      a.boundary a.width a.transit K m] with N he hc
  intro R i D P Λ c t g G T hα hβ hj hr hm hw hl hu hv hp
  refine t.avoid g G hv (η := a.η) (by rwa [hα]) ?_
  have hn : (R:ℝ)/2^i = N := by simpa only [hr,Nat.cast_pow,Nat.cast_two] using t.ratio
  have hs := t.loss (Geometry.core_cover g (T.biUnion rect) t.w)
  change ((t.U g (T.biUnion rect) \ t.V (t.U g (T.biUnion rect))).card : ℝ) ≤
    R^3 * N^(-(t.σ/2)) at hs
  rw [Grid.σ,hα,hj] at hs
  rw [hr]
  refine hc g G T hm hn hw hl hu ?_ ?_ hp
  · rw [← hβ]
    exact Geometry.allowed_subset
  · rw [← hβ]
    exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan
