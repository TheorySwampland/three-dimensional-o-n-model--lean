module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.General

/-! Fix a common shell bound along the returning radii before
choosing the capacity used by all steps of the transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow

open Collision Filter
open Collision.Evolution (middle last BudgetAt Budget)

structure RatesAt (q : Cycle) (ν : State) (z : UnitFn) (Γ : Ring.Gauge) (b : ℕ → ℝ)
    (e : Bool) (k : ℕ) (α γ : ℝ) : Prop where
  nonneg : 0 ≤ α
  upper : α ≤ 2
  low : ∀ {c : ℝ}, 0 < c → Layers.LowersAt q ν z Γ c k γ
  mid : ∀ {c : ℝ}, 0 < c → Layers.LowersAt q ν z Γ c (k+1) (middle e α)
  high : ∀ {c : ℝ}, 0 < c → Layers.LowersAt q ν z Γ c (k+2) (last e α)
  excess : γ = 0 ∨ b (k+3) = 0

variable {ν : State} {z : UnitFn} {Δ α γ : ℝ} {Γ : Ring.Gauge} {q : Cycle}
    {b : ℕ → ℝ} {e : Bool} {k : ℕ}

def Ready (q : Cycle) (Q : BudgetAt ν z Γ) : Prop :=
  ∀ᶠ r in (q.radial : Filter ℝ), Γ.Comparable r Q.C

theorem ready_power (q : Cycle) (Q : Budget ν z Δ) : Ready q Q.general := by
  filter_upwards [q.radial_pos] with r hr
  exact Ring.Gauge.Comparable.mono (Q.regular.comparable hr) (by change (16:ℝ) ≤ Q.C; linarith only [Q.large])

theorem Rates.general (h : Rates q ν z Δ b e k α γ) :
    RatesAt q ν z (Ring.homogeneous Δ) b e k α γ :=
  ⟨h.nonneg,h.upper,fun {_} hc => h.low hc,fun {_} hc => h.mid hc,
    fun {_} hc => h.high hc,h.excess⟩

theorem RatesAt.original (h : RatesAt q ν z (Ring.homogeneous Δ) b e k α γ) :
    Rates q ν z Δ b e k α γ :=
  ⟨h.nonneg,h.upper,fun {_} hc => h.low hc,fun {_} hc => h.mid hc,
    fun {_} hc => h.high hc,h.excess⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow
end
