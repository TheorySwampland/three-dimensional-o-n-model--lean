module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Pair

/-! Signed and absolute doses share one ensemble and one stage ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired

open Collision Filter
open Return (Tail)
open Cloud (Stage)
open Collision.Ring (Stack)
open Collision.Evolution (Ensemble Average FitsAt BudgetAt Budget Band Fresh channel)
open Collision.Coupled (value useStack both pair Clear)
open Replica.Free (Legs)
open scoped Topology

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge}

structure ResultAt (U : Tail) (Q : BudgetAt ν z Γ) (A : Band) (S : Stack) (D : Ensemble)
    (e : Bool) (k d : ℕ) (v : ℝ × ℝ) (w : Bool → ℝ × ℝ) (E L : ℝ) : Prop where
  prob : Average D
  fit : ∀ R ∈ D.support, FitsAt Q A R
  spent : ∀ R ∈ D.support, R.total Q.M = L + S.total Q.M
  bound : ∀ p, ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs},
    Fresh A e c a.2 P N → P.length+N.length ≤ d →
      |value p D ν z e k v a P N - channel ν z (useStack p S) e k (w p) a P N| ≤ E

structure JointAt (U : Tail) (Q : BudgetAt ν z Γ) (A : Band) (S : Stack) (D : Ensemble)
    (k d : ℕ) (v w : ℝ × ℝ) (V W : Bool → ℝ × ℝ) (E : ℝ) : Prop where
  prob : Average D
  fit : ∀ R ∈ D.support, FitsAt Q A R
  bound : ∀ p, ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs},
    Clear A a.2 P N → P.length+N.length ≤ d →
      |both p D ν z k v w a P N - pair ν z (useStack p S) k (V p) (W p) a P N| ≤ E

variable {Δ : ℝ} {Q : Budget ν z Δ} {U : Tail} {A : Band} {S : Stack} {D : Ensemble}
    {e : Bool} {k d : ℕ} {v w : ℝ × ℝ} {V W : Bool → ℝ × ℝ} {E L : ℝ}

theorem Result.general (h : Result U Q A S D e k d v V E L) :
    ResultAt U Q.general A S D e k d v V E L :=
  ⟨h.prob,fun R hr => (h.fit R hr).general,h.spent,h.bound⟩

theorem ResultAt.original (h : ResultAt U Q.general A S D e k d v V E L) :
    Result U Q A S D e k d v V E L :=
  ⟨h.prob,fun R hr => (h.fit R hr).original,h.spent,h.bound⟩

theorem Joint.general (h : Joint U Q A S D k d v w V W E) :
    JointAt U Q.general A S D k d v w V W E :=
  ⟨h.prob,fun R hr => (h.fit R hr).general,h.bound⟩

theorem JointAt.original (h : JointAt U Q.general A S D k d v w V W E) :
    Joint U Q A S D k d v w V W E :=
  ⟨h.prob,fun R hr => (h.fit R hr).original,h.bound⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired
end
