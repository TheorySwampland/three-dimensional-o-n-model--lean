module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Gauge.Power

/-! A budget for a prescribed mesh filter. A common price controls
all the layers already inserted and the proposed innermost shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open Filter
open Collision.Ring (Gauge Control CapacityAt homogeneous Stack)

structure BudgetAt (ν : State) (z : UnitFn) (Γ : Gauge) where
  C : ℝ
  M : ℝ
  T : ℝ
  η : ℝ
  control : Control ν z Γ
  capacity : CapacityAt ν z Γ C M
  large : 256 ≤ C
  total : 0 ≤ T
  leak : 0 < η
  small : η * T * Real.exp (8*T) ≤ 1/4
  tiny : η * (2*T) * Real.exp (8*(2*T)) ≤ 1/4

variable {ν : State} {z : UnitFn} {Γ : Gauge} {Δ : ℝ}

structure FitsAt (Q : BudgetAt ν z Γ) (A : Band) (S : Stack) : Prop where
  strong : S.StrongAt Γ Q.C Q.M Q.T Q.η
  safe : ∀ j, Safe A (S.radius j) (S.zone j)

def addAt (S : Stack) (e : Bool) (Γ : Gauge) (t r : ℝ) :=
  S.push r (Vertical.shellAt e Γ r) t

def costAt (Q : BudgetAt ν z Γ) (A : Band) (d : ℕ) :=
  Replica.Layer.penalty d Q.T * Q.M^2 * (32:ℝ)^(d+d) * max 1 (Γ.rate A.ρ)^d

def Budget.general (Q : Budget ν z Δ) : BudgetAt ν z (homogeneous Δ) :=
  ⟨Q.C,Q.M,Q.T,Q.η,Q.regular.control Q.grid,Q.capacity.general,
    Q.large,Q.total,Q.leak,Q.small,Q.tiny⟩

variable {Q : Budget ν z Δ} {A : Band} {S : Stack}

theorem Fits.general (h : Fits Q A S) : FitsAt Q.general A S :=
  ⟨h.strong.general,h.safe⟩

theorem FitsAt.original (h : FitsAt Q.general A S) : Fits Q A S :=
  ⟨h.strong.original,h.safe⟩

theorem add_power (S : Stack) (e : Bool) (Δ : ℝ) :
    addAt S e (homogeneous Δ) = add S e Δ := rfl

theorem cost_general (Q : Budget ν z Δ) : costAt Q.general = cost Q := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
end
