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

def firstAt (ν : State) (z : UnitFn) (n : ℕ) (Γ : Ring.Gauge) (p w : Site) :=
  Ring.link ν z n p w / Γ.kernel 0 (point n w)

structure PushAt (ν : State) (z : UnitFn) (Γ : Ring.Gauge) (C M T η H ε : ℝ) (S : Stack)
    (r h : ℝ) (e : Point 2) : Prop where
  old : ReadyAt ν z Γ C M T η H ε S
  new : ReadyAt ν z Γ C M T η H r (S.push r (Γ.shell 0 e r) (-h))
  unit : ‖e‖ = 1
  pos : 0 < h
  small : h ≤ 1
  gap : 16*r ≤ ε
  ratio : Γ.rate ε / Γ.rate r ≤ h
  comparable : Γ.Comparable r 16

def SourceAt (ν : State) (z : UnitFn) (Γ : Ring.Gauge) (H R ζ h B : ℝ) (d n : ℕ)
    (P N : List Replica.Free.Dose) (L : ℝ) : Prop :=
  Exterior n H B d P N ∧ |L| ≤ R ∧
    ∀ p, ‖point n p‖ ≤ ζ → |averageSingleAt Stack.empty ν z n Γ B P N p - L| ≤ h

structure ApproxAt (ν : State) (z : UnitFn) (Γ : Ring.Gauge) (H T M R ζ h : ℝ) (d k : ℕ)
    (S : Stack) (δ : ℝ) (J : Coefficient) : Prop where
  pos : 0 < δ
  single : ∀ {B : ℝ}, H ≤ B → ∀ᶠ n : ℕ in Γ.net,
    ∀ {P N L}, SourceAt ν z Γ H R ζ h B d n P N L →
    ∀ p, ‖point n p‖ ≤ δ →
      |Odd.averageSingleAt S ν z n Γ B P N p - L * (1-h)^k| ≤ error (remainder d T M + R) h k
  triple : ∀ {B u : ℝ}, H ≤ B → 0 < u → u ≤ δ → ∀ᶠ n : ℕ in Γ.net,
    ∀ {P N L}, SourceAt ν z Γ H R ζ h B d n P N L →
    ∀ {p q v}, Near n u p q v →
      |Odd.averageTripleAt S ν z n Γ B P N u p q v -
        (Odd.averageTripleAt Stack.empty ν z n Γ B P N u p q v - L * J n u p q v)| ≤
          error (remainder d T M + R) h k

open Collision.Ring (homogeneous)

variable {ν : State} {z : UnitFn} {Δ C M T η H ε R ζ h r δ : ℝ} {S : Stack}
    {d k : ℕ} {e : Point 2} {J : Coefficient}

theorem Push.general (p : Push ν z Δ C M T η H ε S r h e) :
    PushAt ν z (homogeneous Δ) C M T η H ε S r h e :=
  ⟨p.old.general,p.new.general,p.unit,p.pos,p.small,p.gap,p.ratio,
    p.old.regular.comparable p.new.centered.pos⟩

theorem Approx.general (a : Approx ν z Δ H T M R ζ h d k S δ J) :
    ApproxAt ν z (homogeneous Δ) H T M R ζ h d k S δ J :=
  ⟨a.pos,a.single,a.triple⟩

theorem ApproxAt.original (a : ApproxAt ν z (homogeneous Δ) H T M R ζ h d k S δ J) :
    Approx ν z Δ H T M R ζ h d k S δ J :=
  ⟨a.pos,a.single,a.triple⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
end
