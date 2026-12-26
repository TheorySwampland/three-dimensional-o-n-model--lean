module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Definition

/-! Moment estimates at a visit before the coin is used. The weight can
select any subset of entering sites known at that time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep

open Filter MeasureTheory LeeYang PhaseDiagram Moderate Scan Precise
open scoped Topology

variable {N : ℕ+} {a b c : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (P : Plan T R) (j : Fin R)

def x : Table T R N := fun i ω σ =>
  look hab H (coordinate (.inr i) a) (pre hab H P ω (P.atSite j i) σ) σ

def z (c : Fin N) : Table T R N := fun i ω σ =>
  let S := pre hab H P ω (P.atSite j i) σ
  look hab H (fun τ => (τ (.inr i)).val b ^ 2 - (τ (.inr i)).val c ^ 2) S σ +
    2 * look hab H (coordinate (.inr i) c) S σ ^ 2

def rate (u v : ℝ) : ℝ := u ^ (-0.0001 : ℝ) * Real.sqrt v

structure Bounds (c : Fin N) (M u v : ℝ) : Prop where
  first : ∀ w : Table T R N, Weight hab H P j w → w ≤ entrance hab H P j →
    avg H P (fun i ω σ => w i ω σ * (x hab H P j i ω σ - M) ^ 2) ≤
      rate u v * Real.sqrt (avg H P w)
  second : ∀ w : Table T R N, Weight hab H P j w → w ≤ entrance hab H P j →
    avg H P (fun i ω σ => w i ω σ * z hab H P j c i ω σ ^ 2) ≤
      rate u v * Real.sqrt (avg H P w)
  mean : avg H P (fun i ω σ => entrance hab H P j i ω σ * z hab H P j c i ω σ) ≤ rate u v

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep
end
