module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Capacity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Propagation

/-! Induction data for thermal projection. One stack is
chosen for the whole path. Its readings always use the free
state of the mesh in the eventual quantifier. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Collision QFTInfra.Foundation NonGaussian
open Harmonic.Spatial (point)
open Collision.Ring (Gauge Stack)
open Collision.Odd (Centered SourceAt Near Coefficient error remainder)

structure ReadyAt (ν : Path) (z : UnitFn) (Γ : Gauge) (C M T η H ε : ℝ) (S : Stack) : Prop where
  control : Control ν z Γ
  capacity : CapacityAt ν z Γ C M
  nonneg : 0 ≤ T
  valid : S.ValidAt Γ C M T η
  centered : Centered S H ε

variable {ν : Path} {z : UnitFn} {Γ : Gauge} {Δ C M T η H ε : ℝ} {S : Stack}

theorem ReadyAt.pos (h : ReadyAt ν z Γ C M T η H ε S) : 0 < H := by
  linarith only [h.centered.pos,h.centered.small]

structure PushAt (ν : Path) (z : UnitFn) (Γ : Ring.Gauge) (C M T η H ε : ℝ) (S : Stack)
    (r h : ℝ) (e : Point 2) : Prop where
  old : ReadyAt ν z Γ C M T η H ε S
  new : ReadyAt ν z Γ C M T η H r (S.push r (Γ.shell 0 e r) (-h))
  unit : ‖e‖ = 1
  pos : 0 < h
  small : h ≤ 1
  gap : 16*r ≤ ε
  ratio : Γ.rate ε / Γ.rate r ≤ h
  comparable : Γ.Comparable r 16

structure ApproxAt (ν : Path) (z : UnitFn) (Γ : Ring.Gauge) (H T M R ζ h : ℝ) (d k : ℕ)
    (S : Stack) (δ : ℝ) (J : Coefficient) : Prop where
  pos : 0 < δ
  single : ∀ {B : ℝ}, H ≤ B → ∀ᶠ n : ℕ in Γ.net,
    ∀ {P N L}, SourceAt (ν n) z Γ H R ζ h B d n P N L →
    ∀ p, ‖point n p‖ ≤ δ →
      |Collision.Odd.averageSingleAt S (ν n) z n Γ B P N p - L * (1-h)^k| ≤ error (remainder d T M + R) h k
  triple : ∀ {B u : ℝ}, H ≤ B → 0 < u → u ≤ δ → ∀ᶠ n : ℕ in Γ.net,
    ∀ {P N L}, SourceAt (ν n) z Γ H R ζ h B d n P N L →
    ∀ {p q v}, Near n u p q v →
      |Collision.Odd.averageTripleAt S (ν n) z n Γ B P N u p q v -
        (Collision.Odd.averageTripleAt Stack.empty (ν n) z n Γ B P N u p q v - L * J n u p q v)| ≤
          error (remainder d T M + R) h k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
