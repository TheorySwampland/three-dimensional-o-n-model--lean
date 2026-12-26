module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Account.Outer

/-! The cost of a site which never decides is its final pending
magnetization. The tower identity uses the coordinates at the last test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Account

open MeasureTheory LeeYang PhaseDiagram Moderate Moderate.Sweep Scan Trial
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped Classical

variable {N : ℕ+} {k R m : ℕ}
local notation "T" => DyadicTorus k

namespace Setup
variable (B : Setup N k R m)

variable (ω : Tape (DyadicTorus k) (R+1)) (x : DyadicTorus k)

def missed : Set B.Space :=
  {z | ¬∃ i, B.test.place i = .inr x ∧ z ∈ B.stop ω i}

theorem measurable_missed : MeasurableSet (B.missed ω x) := by
  have hs : MeasurableSet {z | ∃ i, B.test.place i = .inr x ∧ z ∈ B.stop ω i} := by
    simp only [Set.ofPred_exists]
    exact .iUnion fun i => (MeasurableSet.const _).inter (B.measurable_stop ω i)
  exact hs.compl

theorem missed_outer (σ : Vertex T → Spin N) :
    outer B.a B.b σ ∈ B.missed ω x ↔
      enter B.hab B.H B.P ω σ (B.P.atSite (Fin.last R) x) ∧
      ¬accept B.hab B.H B.P ω σ (B.P.atSite (Fin.last R) x) := by
  rw [← not_settled]
  simp only [missed, Set.mem_ofPred_eq, settled, B.outer_stop, Test.place, test, Sum.inr.injEq]

theorem terminal :
    (∫ z, B.test.baseCost ω B.D x z ∂B.D.law) =
      mean B.H (Stage.pending B.hab B.H B.P (Fin.last R) x ω) := by
  let g := (B.missed ω x).indicator (fun _ => (1:ℝ))
  have hg : Tame g := (Tame.const _).indicator (B.measurable_missed ω x)
  have he (z : B.Space) :
      B.test.baseCost ω B.D x z = g z * B.D.mag (.inr x) z := by
    change (B.missed ω x).indicator _ z = _
    simp only [g, Set.indicator, ite_mul, one_mul, zero_mul]
  rw [mean_pending B.hab B.H B.P B.cont ω x]
  simp_rw [he]
  refine (integral_mag B.hab B.β (dyadicProjection k) B.s B.h hg (.inr x)).trans ?_
  refine congrArg (mean B.H) (funext fun σ => ?_)
  simp only [g, Set.indicator, B.missed_outer, ite_mul, one_mul, zero_mul]

end Setup

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Account
end
