module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Proof
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Price
import Mathlib.Tactic.Linarith

/-! A finite family of possible geometric witnesses.
The same budget bounds the exceptional comparison cost and the
weighted count of all possible lists of hits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep

open Finset Function MeasureTheory ProbabilityTheory
open Stress.Fixed.Gap.Report (Test)
open Frontier (Bounded Reads Compare Cross alarm bounded_alarm triggered mem_triggered)
open scoped Classical ProbabilityTheory

variable {T Ω A : Type} [MeasurableSpace Ω] {s : State T} {i : T}
    {θ δ : ℝ} {W : State T → ℝ} {μ ν : Measure Ω} {f g : Ω → ℝ}
    {P Q : Kernel Ω Ω} {J : T → Ω → ℝ} {a : Ω → A} {F : Finset (Finset T)}

open Frontier (total moment Display slice alarm_mean)

variable {K : ℕ} {D ρ q ε : ℝ} {ok : Finset T → Prop}

structure Census {T : Type} (K : ℕ) (D ρ δ : ℝ) (ok : Finset T → Prop) where
  family : Finset (Witness T)
  many : Limited family D
  bound : cost family ρ ≤ δ

namespace Census

variable (c : Census K D ρ δ ok)

def fail (s : State T) := Covered c.family K ok s

def lists : Finset (Finset T) := choices c.family ok

theorem valid {S : Finset T} (h : S ∈ c.lists) : ok S := by
  obtain ⟨_,_,_,ho⟩ := mem_choices.mp h
  exact ho

theorem sum (hr : Rate K θ D ρ q) : total c.lists q ≤ δ :=
  (hr.total c.many ok).trans c.bound

theorem probability [IsFiniteMeasure μ] (hr : Rate K θ D ρ q) (hj : ∀ i, Bounded (J i))
    (hs : ∀ S, ok S → moment μ J S ≤ q^S.card) : (∫ ω, alarm c.lists J ω ∂μ) ≤ δ :=
  (alarm_mean hj c.lists).trans ((sum_le_sum fun S hS => hs S (c.valid hS)).trans (c.sum hr))

variable [Fintype T] [IsProbabilityMeasure μ]

theorem cross [IsProbabilityMeasure ν] (hr : Rate K θ D ρ q) (hj : ∀ i, Bounded (J i))
    (hs : Runs c.fail J a θ μ ν) : Cross μ ν a δ c.lists J :=
  (charge_control hr.threshold c.family K).cross hj
    (fun _ h => Covered.secures h hr.threshold) ((hr.start c.family).trans c.bound) hs

variable {X Y Z : Type} [Fintype X] [Fintype A] {r : Ω → X} {p : X → ℝ}
    {k : X → Y} {u : X → A} {l : Y → Z}

theorem price (hr : Rate K θ D ρ q) (hj : ∀ i, Bounded (J i))
    (hs : ∀ S, ok S → moment μ J S ≤ q^S.card)
    (hp : Display μ r p)
    (hc : ∀ x, 0 < p x →
      Runs c.fail J (u ∘ r) θ (slice μ r k (k x)) (slice μ r (l ∘ k) (l (k x)))) :
    Trace.cost univ p k u l ≤ 6*δ := by
  refine (hp.cost hj (P := c.lists) (δ := δ) ?_).trans ?_
  · intro x hx
    have hl {U : Type} (a : X → U) : IsProbabilityMeasure (slice μ r a (a x)) := by
      have hm := hp.slice_one a hx
      rw [integral_const,smul_eq_mul,mul_one] at hm
      exact ⟨(ENNReal.toReal_eq_one_iff _).mp hm⟩
    have : IsProbabilityMeasure (slice μ r k (k x)) := hl k
    have : IsProbabilityMeasure (slice μ r (l ∘ k) (l (k x))) := hl (l ∘ k)
    exact c.cross hr hj (hc x hx)
  linarith only [c.probability hr hj hs]

end Census

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep
end
