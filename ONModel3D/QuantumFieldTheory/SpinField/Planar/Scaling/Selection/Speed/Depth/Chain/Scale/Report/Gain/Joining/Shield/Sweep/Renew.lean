module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Census
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Renew
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Join the fixed-depth comparison with the renewal
of all raw hits. Only the single-sample report and reference
moments are required at the leaves. -/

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

open Frontier (Layout Survey Good Boundary Exterior Middle Children Step Budget reference)

variable {K : ℕ} {D ρ q ε : ℝ} {L : Layout T} {X : Survey T Ω}

structure Price (K : ℕ) (θ D ρ q ε δ : ℝ) : Prop where
  rate : Rate K θ D ρ q
  positive : 0 < θ
  gain : 0 < q
  unit : q ≤ 1
  near : δ ≤ θ/8
  small : δ ≤ ε
  square : δ ≤ q^2
  fee : 3*(8/θ)*q ≤ 1

theorem Census.budget {ok : Finset T → Prop} (c : Census K D ρ δ ok)
    (h : Price K θ D ρ q ε δ) :
    Budget c.lists ε q (8/θ) := by
  have hθ := h.positive
  have ht := c.sum h.rate
  refine ⟨h.gain,h.unit,by positivity,ht.trans h.small,?_⟩
  calc
    _ ≤ 8/θ*(q^2+q^2+q^2) := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (ht.trans h.square)) (by positivity)
    _ = 3*(8/θ)*q*q := by ring
    _ ≤ q := mul_le_of_le_one_left h.gain.le h.fee

variable [Fintype T] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem Census.renew {H R : Kernel Ω Ω} [IsMarkovKernel H] [IsMarkovKernel P]
    [IsMarkovKernel R] [IsMarkovKernel Q] {ex : Exterior Ω}
    (c : Census K D ρ δ (Children L i)) (h : Price K θ D ρ q ε δ)
    (hj : ∀ j, Bounded (X.hit j)) (he : X.choices i = c.lists)
    (hf : Good X L μ ν ε i (X.first i)) (hg : Bounded (X.second i))
    (hp : X.report i (X.second i))
    (hb : Boundary X L μ i ex H)
    (hm : Middle X (reference L μ ν i) i a θ H P R Q)
    (hc : ∀ x, Runs c.fail X.hit a θ (R x) (P x)) :
    Step X L μ ν ε q (8/θ) i := by
  have : IsProbabilityMeasure (reference L μ ν i) := by
    unfold reference
    split <;> infer_instance
  have ht := hm.detect hj hf.bounded hg h.near (fun x => by
    rw [he]
    exact c.cross h.rate hj (hc x))
  apply hb.step ht h.positive hj hf hg hp (hm.mean hj)
  · rw [he]
    exact c.budget h
  intro S hS
  rw [he] at hS
  exact c.valid hS

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep
end
