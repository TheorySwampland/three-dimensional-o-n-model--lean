module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Invoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Pay signed and zero-order terminal estimates simultaneously with constants chosen before the stopping radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock

open Finset Filter WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open Real (exp log)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {b : Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {D A₀ C b₀ q δ χ : ℝ} {B : ℕ}
    {a : Arm.Rate} {u : Setting ν b D (A₀+1) (C+1) q a}
    {L j n k : ℕ} {M H c A E K Z σ : ℝ}

variable {p : Fund ν b D A₀ C b₀ B} (t : Budget p.u k L A σ)

open Compare (charge cap realCost)

def OnTime (p : Fund ν b D A₀ C b₀ B) (t : Budget p.u k L A σ) (G Z η : ℝ) (j : ℕ) :=
  1 ≤ j ∧ ∀ (hj : 1 ≤ j) (r : ℝ),
    let d := t.fee r j hj
    exp (-((j:ℝ)^2)) ≤ d.η ∧ d.η ≤ Layout.precision d.u ∧
    d.u.H*(d.u.Z*d.η*d.u.cap) ≤ p.δ/2 ∧ 6*exp (σ*j) ≤ d.B^j ∧
    d.Paid (charge d) (cap d) (exp (-σ*j)) ∧
    ∀ η' ≤ η, d.Paid (realCost d p.c G Z η' * d.u.M₀) (cap d) (exp (-σ*j))

include t in
theorem on_time (hA : 0 < A) (hσ : σ < A) (G Z η : ℝ) :
    ∀ᶠ j in atTop, OnTime p t G Z η j := by
  let d₀ := t.fee 1 1 le_rfl
  filter_upwards [eventually_ge_atTop 1,tolerances t,beginning hσ,
    large hA (charge d₀),large hA (cap d₀),
    large hA (realCost d₀ p.c G Z η*d₀.u.M₀)]
    with j hj hv hl hk hh he
  refine ⟨hj,fun hj' r => ⟨hv.1,hv.2.1,hv.2.2,hl.trans (t.initial r hj'),
    t.paid r hj' hk hh,fun η' hη => t.paid r hj' (le_trans ?_ he) hh⟩⟩
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans d₀.u.forward.1)
  have ht := d₀.u.tuning.weight
  have hm := le_max_left 1 (p.c * max G Z)
  change realCost d₀ p.c G Z η' ≤ realCost d₀ p.c G Z η
  exact mul_le_mul_of_nonneg_left hη (mul_nonneg
    (mul_nonneg (mul_nonneg (zero_le_one.trans ht) (Nat.cast_nonneg _)) (mul_self_nonneg p.c))
    (pow_nonneg (zero_le_one.trans hm) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock
end
