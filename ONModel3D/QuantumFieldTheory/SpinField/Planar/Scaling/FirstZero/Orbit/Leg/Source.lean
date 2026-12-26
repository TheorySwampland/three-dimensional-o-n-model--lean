module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Blend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Select

/-! A moving atom can replace a point window across the separating
plane. This gives the limiting single-site response at every such
center and a uniform estimate in a neighborhood of the origin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open NonGaussian.Harmonic.Spatial (point)
open Cloud (Stage atom points)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Γ : Ring.Gauge} {Δ : ℝ}
    {U : Tail} {X Y : List (Point 2)}

theorem tendsto_raw_single_at (h : SampleAt ν S z μ Γ U) {p : Stage → Site} {x : Point 2}
    (hp : Tendsto (fun a => point a.2 (p a)) (stage U : Filter Stage) (𝓝 x))
    {w : Ring.Wall} (hx : w.gap x < 0) (hw : ∀ u ∈ X ++ Y, 0 < w.gap u)
    (hd : X.Disjoint Y) :
    Tendsto (fun a : Stage => Odd.raw ν z a.2 [atom (p a)] [] [] [] (points X a) (points Y a))
      (stage U : Filter Stage) (𝓝 (Odd.blend (joint U ν z) [x] [] [] [] X Y)) := by
  refine tendsto_raw_of_on U (A := fun a => [atom (p a)]) (B := fun _ => [])
    (C := fun _ => []) (D := fun _ => []) (U := [x]) (V := []) (W := []) (Z := []) ?_ ?_
  · intro P hP N hN
    have hw' : ∀ u ∈ P ++ N, 0 < w.gap u := by
      intro u hu
      exact hw _ (List.mem_append.mpr ((List.mem_append.mp hu).imp (fun e => hP e) (fun e => hN e)))
    exact atom_replace_on h.toSnapshot hp hx hw' (fun {_} hi hj => hd (hP hi) (hN hj))
  · intro P hP N hN
    exact tendsto_joint_on U h.toSeparatedBound
      (show P.Disjoint N from fun {_} hi hj => hd (hP hi) (hN hj))

theorem tendsto_averageSingle_at (h : SampleAt ν S z μ Γ U) (B : ℝ) {p : Stage → Site} {x : Point 2}
    (hp : Tendsto (fun a => point a.2 (p a)) (stage U : Filter Stage) (𝓝 x))
    {w : Ring.Wall} (hx : w.gap x < 0) (hw : ∀ u ∈ X ++ Y, 0 < w.gap u)
    (hd : X.Disjoint Y) :
    Tendsto (fun a : Stage => Odd.averageSingleAt Ring.Stack.empty ν z a.2 Γ B
      (points X a) (points Y a) (p a)) (stage U : Filter Stage)
        (𝓝 (responseAt U ν z Γ B [x] [] X Y)) := by
  refine ((tendsto_raw_single_at h hp hx hw hd).div_const (Odd.normalAt Γ B Y.length)).congr' ?_
  refine Eventually.of_forall fun a => ?_
  simp only [Odd.averageSingle_empty_at h.free,points,List.length_map]

theorem uniform_single_at (h : SampleAt ν S z μ Γ U) (B : ℝ) {w : Ring.Wall} (hx : w.gap 0 < 0)
    (hw : ∀ u ∈ X ++ Y, 0 < w.gap u) (hd : X.Disjoint Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ a in (stage U : Filter Stage), ∀ p : Site, ‖point a.2 p‖ ≤ ζ →
      |Odd.averageSingleAt Ring.Stack.empty ν z a.2 Γ B (points X a) (points Y a) p -
        responseAt U ν z Γ B [0] [] X Y| ≤ ε := by
  simpa only [dist_zero_right] using
    mover_uniform U (x := 0) (F := fun a => Odd.averageSingleAt Ring.Stack.empty ν z a.2 Γ B
      (points X a) (points Y a)) (fun _ hp => tendsto_averageSingle_at h B hp hx hw hd) hε

theorem tendsto_raw_single (h : Sample ν S z μ Δ U) {p : Stage → Site} {x : Point 2}
    (hp : Tendsto (fun a => point a.2 (p a)) (stage U : Filter Stage) (𝓝 x))
    {w : Ring.Wall} (hx : w.gap x < 0) (hw : ∀ u ∈ X ++ Y, 0 < w.gap u)
    (hd : X.Disjoint Y) :
    Tendsto (fun a : Stage => Odd.raw ν z a.2 [atom (p a)] [] [] [] (points X a) (points Y a))
      (stage U : Filter Stage) (𝓝 (Odd.blend (joint U ν z) [x] [] [] [] X Y)) :=
  tendsto_raw_single_at h.general hp hx hw hd

theorem tendsto_averageSingle (h : Sample ν S z μ Δ U) (B : ℝ) {p : Stage → Site} {x : Point 2}
    (hp : Tendsto (fun a => point a.2 (p a)) (stage U : Filter Stage) (𝓝 x))
    {w : Ring.Wall} (hx : w.gap x < 0) (hw : ∀ u ∈ X ++ Y, 0 < w.gap u)
    (hd : X.Disjoint Y) :
    Tendsto (fun a : Stage => Odd.averageSingle Ring.Stack.empty ν z a.2 Δ B
      (points X a) (points Y a) (p a)) (stage U : Filter Stage)
        (𝓝 (response U ν z Δ B [x] [] X Y)) :=
  tendsto_averageSingle_at h.general B hp hx hw hd

theorem uniform_single (h : Sample ν S z μ Δ U) (B : ℝ) {w : Ring.Wall} (hx : w.gap 0 < 0)
    (hw : ∀ u ∈ X ++ Y, 0 < w.gap u) (hd : X.Disjoint Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ a in (stage U : Filter Stage), ∀ p : Site, ‖point a.2 p‖ ≤ ζ →
      |Odd.averageSingle Ring.Stack.empty ν z a.2 Δ B (points X a) (points Y a) p -
        response U ν z Δ B [0] [] X Y| ≤ ε :=
  uniform_single_at h.general B hx hw hd hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
