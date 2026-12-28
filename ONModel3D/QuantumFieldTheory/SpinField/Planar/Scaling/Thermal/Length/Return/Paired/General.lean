module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Pair

/-! The signed and absolute doses use one ensemble. All words in
each comparison are evaluated at the temperature of the same stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Paired

open Collision Filter
open FirstZero.Return (Tail)
open FirstZero.Orbit (stage)
open Cloud (Stage)
open Collision.Ring (Stack)
open Collision.Evolution (Ensemble Average Fresh channel)
open Collision.Coupled (value useStack both pair Clear)
open Replica.Free (Legs)
open scoped Topology

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge}

structure ResultAt (U : Tail) (Q : BudgetAt ν z Γ) (A : Evolution.Band) (S : Stack) (D : Ensemble)
    (e : Bool) (k d : ℕ) (v : ℝ × ℝ) (w : Bool → ℝ × ℝ) (E L : ℝ) : Prop where
  prob : Average D
  fit : ∀ R ∈ D.support, FitsAt Q A R
  spent : ∀ R ∈ D.support, R.total Q.M = L + S.total Q.M
  bound : ∀ p, ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs},
    Fresh A e c a.2 P N → P.length+N.length ≤ d →
      |value p D (ν a.2) z e k v a P N - channel (ν a.2) z (useStack p S) e k (w p) a P N| ≤ E

structure JointAt (U : Tail) (Q : BudgetAt ν z Γ) (A : Evolution.Band) (S : Stack) (D : Ensemble)
    (k d : ℕ) (v w : ℝ × ℝ) (V W : Bool → ℝ × ℝ) (E : ℝ) : Prop where
  prob : Average D
  fit : ∀ R ∈ D.support, FitsAt Q A R
  bound : ∀ p, ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs},
    Clear A a.2 P N → P.length+N.length ≤ d →
      |both p D (ν a.2) z k v w a P N - pair (ν a.2) z (useStack p S) k (V p) (W p) a P N| ≤ E

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Paired
end
