module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Blend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Far.Eval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Allow

/-! Uniform convergence of the single insertion gives a source on the sample. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg

open Collision Filter QFTInfra.Foundation
open FirstZero.Orbit (stage mover_uniform)
open FirstZero.Return (Tail)
open NonGaussian.Harmonic.Spatial (point)
open Cloud (Stage atom points)
open scoped Topology

section

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Γ : Ring.Gauge}
    {U : Tail} {X Y : List (Point 2)}

theorem tendsto_raw_single_at (h : SampleAt ν S z μ Γ U) {p : Stage → Site} {x : Point 2}
    (hp : Tendsto (fun a => point a.2 (p a)) (stage U : Filter Stage) (𝓝 x))
    {w : Ring.Wall} (hx : w.gap x < 0) (hw : ∀ u ∈ X ++ Y, 0 < w.gap u)
    (hd : X.Disjoint Y) :
    Tendsto (fun a : Stage => Collision.Odd.raw (ν a.2) z a.2 [atom (p a)] [] [] [] (points X a) (points Y a))
      (stage U : Filter Stage) (𝓝 (Collision.Odd.blend (joint U ν z) [x] [] [] [] X Y)) := by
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
    Tendsto (fun a : Stage => Collision.Odd.averageSingleAt Ring.Stack.empty (ν a.2) z a.2 Γ B
      (points X a) (points Y a) (p a)) (stage U : Filter Stage)
        (𝓝 (responseAt U ν z Γ B [x] [] X Y)) := by
  refine ((tendsto_raw_single_at h hp hx hw hd).div_const (Collision.Odd.normalAt Γ B Y.length)).congr' ?_
  refine Eventually.of_forall fun a => ?_
  simp only [Return.Odd.averageSingle_empty_at (h.free a.2),points,List.length_map]

theorem uniform_single_at (h : SampleAt ν S z μ Γ U) (B : ℝ) {w : Ring.Wall} (hx : w.gap 0 < 0)
    (hw : ∀ u ∈ X ++ Y, 0 < w.gap u) (hd : X.Disjoint Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ a in (stage U : Filter Stage), ∀ p : Site, ‖point a.2 p‖ ≤ ζ →
      |Collision.Odd.averageSingleAt Ring.Stack.empty (ν a.2) z a.2 Γ B (points X a) (points Y a) p -
        responseAt U ν z Γ B [0] [] X Y| ≤ ε := by
  simpa only [dist_zero_right] using
    mover_uniform U (x := 0) (F := fun a => Collision.Odd.averageSingleAt Ring.Stack.empty (ν a.2) z a.2 Γ B
      (points X a) (points Y a)) (fun _ hp => tendsto_averageSingle_at h B hp hx hw hd) hε

end

open Pole (Admits)

variable {U : Tail} {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {H B R ζ ζ' ε L : ℝ} {d : ℕ} {X Y : List (Point 2)}

theorem source_at (hA : Admits H B d X Y) (h : SampleAt ν S z μ Γ U)
    {w : Ring.Wall} (hx : w.gap 0 < 0) (hw : ∀ u ∈ X ++ Y, 0 < w.gap u)
    (hL : |responseAt U ν z Γ B [0] [] X Y| ≤ R) (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ SourceAt U ν z Γ H R ζ ε B d X Y (responseAt U ν z Γ B [0] [] X Y) := by
  obtain ⟨ζ,hζ,hs⟩ := uniform_single_at h B hx hw hA.disjoint hε
  exact ⟨ζ,hζ,((exterior U hA).and hs).mono fun _ ha => ⟨ha.1,hL,ha.2⟩⟩

theorem SourceAt.shrink (h : SourceAt U ν z Γ H R ζ ε B d X Y L) (hζ : ζ' ≤ ζ) :
    SourceAt U ν z Γ H R ζ' ε B d X Y L :=
  h.mono fun _ ha => ⟨ha.1,ha.2.1,fun p hp => ha.2.2 p (hp.trans hζ)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg
