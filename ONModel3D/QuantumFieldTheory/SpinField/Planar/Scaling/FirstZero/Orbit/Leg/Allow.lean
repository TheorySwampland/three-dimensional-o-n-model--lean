module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Allow.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Allow

/-! The uniform one-leg limit supplies the projection hypothesis
for every sufficiently small window on the selected tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision QFTInfra.Foundation
open Return (Tail)
open Pole (Admits)

variable {U : Tail} {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {Δ H B R ζ ζ' ε L : ℝ} {d : ℕ} {X Y : List (Point 2)}

theorem source_at (hA : Admits H B d X Y) (h : SampleAt ν S z μ Γ U)
    {w : Ring.Wall} (hx : w.gap 0 < 0) (hw : ∀ u ∈ X ++ Y, 0 < w.gap u)
    (hL : |responseAt U ν z Γ B [0] [] X Y| ≤ R) (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ SourceAt U ν z Γ H R ζ ε B d X Y (responseAt U ν z Γ B [0] [] X Y) := by
  obtain ⟨ζ,hζ,hs⟩ := uniform_single_at h B hx hw hA.disjoint hε
  exact ⟨ζ,hζ,((exterior U hA).and hs).mono fun _ ha => ⟨ha.1,hL,ha.2⟩⟩

theorem SourceAt.shrink (h : SourceAt U ν z Γ H R ζ ε B d X Y L) (hζ : ζ' ≤ ζ) :
    SourceAt U ν z Γ H R ζ' ε B d X Y L :=
  h.mono fun _ ha => ⟨ha.1,ha.2.1,fun p hp => ha.2.2 p (hp.trans hζ)⟩

theorem source (hA : Admits H B d X Y) (h : Sample ν S z μ Δ U)
    {w : Ring.Wall} (hx : w.gap 0 < 0) (hw : ∀ u ∈ X ++ Y, 0 < w.gap u)
    (hL : |response U ν z Δ B [0] [] X Y| ≤ R) (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ Source U ν z Δ H R ζ ε B d X Y (response U ν z Δ B [0] [] X Y) :=
  source_at hA h.general hx hw hL hε

theorem Source.shrink (h : Source U ν z Δ H R ζ ε B d X Y L) (hζ : ζ' ≤ ζ) :
    Source U ν z Δ H R ζ' ε B d X Y L :=
  SourceAt.shrink (Γ := Ring.homogeneous Δ) h hζ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
