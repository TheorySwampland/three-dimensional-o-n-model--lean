module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Energy

/-! The dyadic charge history suffices for two criteria on the
original normalized observable. Both criteria use four finite sums
at time t, with a common allowance for the inner and outer cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail

open Critical NonGaussian MeasureTheory Filter Set
open Contact (width)
open Speed (spacing error)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {H : ℝ → ℝ} {β ξ τ μ R : ℝ}

def reading (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : RealTest) (i : Separate.Test)
    (ξ τ t : ℝ) : ℝ := score ν (spacing t) (scale ξ τ t) p (width ξ τ t) i

theorem reading_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : RealTest) (i : Separate.Test)
    (ξ τ t : ℝ) :
    reading ν p i ξ τ t = Contact.restricted ν (spacing t) (probe ξ τ t p) (width ξ τ t) i :=
  score_eq _ _ _ _ _ _

theorem measurable_reading (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : RealTest)
    (i : Separate.Test) (ξ τ : ℝ) : Measurable (reading ν p i ξ τ) := by
  rw [funext (reading_eq ν p i ξ τ)]
  exact measurable_restricted ν p i ξ τ

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test) (hμ : 0 < μ) (hR : 1 ≤ R)
    (hcharge : ∀ᶠ j : ℕ in atTop, Charge.Regular (Charge.mass ν) μ R (2 ^ j))
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hτ : 0 < τ)

include hν hS hp hμ hR hcharge hξ hξ₁ hτ

theorem reading_error : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop,
    |residual ν (spacing t) p i - reading ν p i ξ τ t| ≤ C * error ξ t ^ τ := by
  obtain ⟨u, V, _, hu, _, hV, _, hreg, _⟩ :=
    Record.Axis.both_of_charge_history hν hμ hR hcharge
  obtain ⟨_, _, C, _, _, hC, hc⟩ := comparison hν hS hp i hξ hξ₁ hτ
    (by positivity : 0 < 3 / 2 + u) hV.le (Eventually.of_forall fun _ => hreg _)
  have hm : min τ (τ * (3 / 2 + u)) = τ :=
    min_eq_left (le_mul_of_one_le_right hτ.le (by linarith))
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc] with t ht
  rw [reading_eq]
  simpa only [hm] using ht.2.2

theorem reading_speed (hH : ∀ᶠ t in atTop, 0 ≤ H t) (hβ : β < ξ) :
    Speed.Bound H β (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) ↔
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, |reading ν p i ξ τ t| ≤ C * (H t + error β t) := by
  obtain ⟨u, V, _, hu, _, hV, _, hreg, _⟩ :=
    Record.Axis.both_of_charge_history hν hμ hR hcharge
  simp only [reading_eq]
  exact bound_iff hν hS hp i hH hβ hξ hξ₁ hτ
    (by positivity : 0 < 3 / 2 + u) hV.le (Eventually.of_forall fun _ => hreg _)

theorem reading_energy :
    (∃ T, IntegrableOn (fun t => deriv (fun s => Separate.read i
      (law ν S (probeUnit ν S p) (spacing s))) t ^ 2) (Ioi T)) ↔
    ∃ T, IntegrableOn (fun t => reading ν p i ξ τ t ^ 2) (Ioi T) := by
  obtain ⟨u, V, _, hu, _, hV, _, hreg, _⟩ :=
    Record.Axis.both_of_charge_history hν hμ hR hcharge
  simp only [reading_eq]
  exact energy_iff hν hS hp i hξ hξ₁ hτ
    (by positivity : 0 < 3 / 2 + u) hV.le (Eventually.of_forall fun _ => hreg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail
end
