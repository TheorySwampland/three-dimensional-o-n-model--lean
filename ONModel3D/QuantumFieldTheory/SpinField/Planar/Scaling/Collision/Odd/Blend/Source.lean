module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Select

/-! The distinguished leg is a moving site. In each exterior assignment
the first copy has this leg across the plane and the second copy has
only point windows. Their joint limit gives the empty-stack source. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Filter NonGaussian QFTInfra.Foundation
open Harmonic.Spatial (point)
open Cloud (Stage cluster atom points joint)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {b : ℕ → ℝ} {X Y : List (Point 2)}

theorem tendsto_raw_single (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hc : CollisionLaw μ Δ b) {p : Stage → Site} {x : Point 2}
    (hp : Tendsto (fun a => point a.2 (p a)) (cluster : Filter Stage) (𝓝 x))
    {w : Ring.Wall} (hx : w.gap x < 0) (hw : ∀ u ∈ X ++ Y, 0 < w.gap u)
    (hd : X.Disjoint Y) :
    Tendsto (fun a : Stage => raw ν z a.2 [atom (p a)] [] [] [] (points X a) (points Y a))
      (cluster : Filter Stage) (𝓝 (blend (joint ν z) [x] [] [] [] X Y)) := by
  refine tendsto_raw_of (A := fun a => [atom (p a)]) (B := fun _ => [])
    (C := fun _ => []) (D := fun _ => []) (U := [x]) (V := []) (W := []) (Z := []) ?_ ?_
  · intro P hP N hN
    have hw' : ∀ u ∈ P ++ N, 0 < w.gap u := by
      intro u hu
      exact hw _ (List.mem_append.mpr ((List.mem_append.mp hu).imp (fun e => hP e) (fun e => hN e)))
    exact Cloud.atom_replace h hg hc hp hx hw' (fun {_} hi hj => hd (hP hi) (hN hj))
  · intro P hP N hN
    exact Cloud.tendsto_joint h.toRegular hg
      (show P.Disjoint N from fun {_} hi hj => hd (hP hi) (hN hj))

theorem tendsto_averageSingle (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hc : CollisionLaw μ Δ b) (B : ℝ) {p : Stage → Site}
    (hp : Tendsto (fun a => point a.2 (p a)) (cluster : Filter Stage) (𝓝 0))
    {w : Ring.Wall} (hx : w.gap 0 < 0) (hw : ∀ u ∈ X ++ Y, 0 < w.gap u)
    (hd : X.Disjoint Y) :
    Tendsto (fun a : Stage => averageSingle Ring.Stack.empty ν z a.2 Δ B
      (points X a) (points Y a) (p a)) (cluster : Filter Stage)
        (𝓝 (response ν z Δ B [0] [] X Y)) := by
  refine ((tendsto_raw_single h hg hc hp hx hw hd).div_const (normal Δ B Y.length)).congr' ?_
  refine Eventually.of_forall fun a => ?_
  simp only [averageSingle_empty h.free,points,List.length_map]

theorem uniform_single (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hc : CollisionLaw μ Δ b) (B : ℝ) {w : Ring.Wall} (hx : w.gap 0 < 0)
    (hw : ∀ u ∈ X ++ Y, 0 < w.gap u) (hd : X.Disjoint Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ a in (cluster : Filter Stage), ∀ p : Site, ‖point a.2 p‖ ≤ ζ →
      |averageSingle Ring.Stack.empty ν z a.2 Δ B (points X a) (points Y a) p -
        response ν z Δ B [0] [] X Y| ≤ ε := by
  simpa only [dist_zero_right] using
    Cloud.mover_uniform (x := 0) (F := fun a => averageSingle Ring.Stack.empty ν z a.2 Δ B
      (points X a) (points Y a)) (fun _ hp => tendsto_averageSingle h hg hc B hp hx hw hd) hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
