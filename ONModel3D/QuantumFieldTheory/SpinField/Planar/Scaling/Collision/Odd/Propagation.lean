module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Window.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Error

/-! Per-shell comparisons at fixed geometry. The first kernel carries
one short edge, the second carries the actual four-point reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open NonGaussian QFTInfra.Foundation
open Collision.Ring (Stack Zone shell factor)
open Harmonic.Spatial (point)

def mean (D : Zone) (n : ℕ) (f : Site → ℝ) := Ring.avg n D.center D.width f

def first (ν : State) (z : UnitFn) (n : ℕ) (Δ : ℝ) (p w : Site) :=
  Ring.link ν z n p w / powerKernel Δ 0 (point n w)

structure Push (ν : State) (z : UnitFn) (Δ C M T η H ε : ℝ) (S : Stack)
    (r h : ℝ) (e : Point 2) : Prop where
  old : Ready ν z Δ C M T η H ε S
  new : Ready ν z Δ C M T η H r (S.push r (shell Δ 0 e r) (-h))
  unit : ‖e‖ = 1
  pos : 0 < h
  small : h ≤ 1
  gap : 16*r ≤ ε
  ratio : factor Δ ε / factor Δ r ≤ h

def Source (ν : State) (z : UnitFn) (Δ H R ζ h B : ℝ) (d n : ℕ)
    (P N : List Replica.Free.Dose) (L : ℝ) : Prop :=
  Exterior n H B d P N ∧ |L| ≤ R ∧
    ∀ p, ‖point n p‖ ≤ ζ → |averageSingle Stack.empty ν z n Δ B P N p - L| ≤ h

abbrev Coefficient := ℕ → ℝ → Site → Site → Site → ℝ

structure Approx (ν : State) (z : UnitFn) (Δ H T M R ζ h : ℝ) (d k : ℕ)
    (S : Stack) (δ : ℝ) (J : Coefficient) : Prop where
  pos : 0 < δ
  single : ∀ {B : ℝ}, H ≤ B → ∀ᶠ n : ℕ in Filter.atTop,
    ∀ {P N L}, Source ν z Δ H R ζ h B d n P N L →
    ∀ p, ‖point n p‖ ≤ δ →
      |Odd.averageSingle S ν z n Δ B P N p - L * (1-h)^k| ≤ error (remainder d T M + R) h k
  triple : ∀ {B u : ℝ}, H ≤ B → 0 < u → u ≤ δ → ∀ᶠ n : ℕ in Filter.atTop,
    ∀ {P N L}, Source ν z Δ H R ζ h B d n P N L →
    ∀ {p q v}, Near n u p q v →
      |Odd.averageTriple S ν z n Δ B P N u p q v -
        (Odd.averageTriple Stack.empty ν z n Δ B P N u p q v - L * J n u p q v)| ≤
          error (remainder d T M + R) h k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
end
