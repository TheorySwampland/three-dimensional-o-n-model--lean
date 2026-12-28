module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Radius
import Mathlib.Tactic.Ring

/-!
# Uniform elimination on a shrinking physical support

Only the second estimate of the moving comparison is needed to
replace the true lattice response at positive distance. Keeping its
domain explicit allows passage to integrable local responses.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Filter MeasureTheory
open scoped Topology

/-- The prediction conclusion of the moving comparison, with a common
threshold and exponent for all local observables in the given domain. -/
def UniformElimination (P : Observable → Prop) (L : Observable → ℝ)
    (U : Observable) (ε η : ℝ) : Prop :=
  ∃ J : ℝ, 0 < J ∧ ∃ K : ℕ, 0 < K ∧ ∀ᶠ r : ℕ in atTop, ∀ t, K * r ≤ t →
    ∀ X, P X → DependsOn X (box r : Set Site) → ∀ M, PredictionBound ε r t X M →
      ∀ n, t ≤ n → PredictionBound ε r n (X - L X • U) (J * ((t : ℝ) / n) ^ η * M)

namespace UniformElimination

variable {P : Observable → Prop} {L : Observable → ℝ} {U : Observable} {ε η : ℝ}

theorem of_movingComparison {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Δ B : ℝ} {z : Spacing → Spacing} {D : Calibration} {p : Part}
    (hmove : MovingComparison ν Δ B z D p ε η) :
    UniformElimination (Admissible p) (D.coefficient p)
      (template Δ B z (D.base p) (polarization p)) ε η := by
  obtain ⟨J, hJ, hj⟩ := hmove
  obtain ⟨K, hK, hk⟩ := hj 1 one_pos
  refine ⟨J, hJ, K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (D.base p).val] with r hr t ht X hX hs M hM
  exact (hk r hr t ht X hX hs M hM).2

/-- The hypotheses on the initial response are at its own support
radius, even when that radius diverges. -/
theorem local_prediction {X : ℕ → Observable} {h : ℕ → ℝ} {r : ℕ → ℕ}
    {a δ A C p q : ℝ}
    (he : UniformElimination P L U ε η) (hpred : PredictionComparison P)
    (hε : 0 ≤ ε) (hη : 0 < η) (hh : ReportScaleBound h a δ)
    (hA : 0 < A) (hC : 0 < C) (hr : Tendsto r atTop atTop)
    (hsize : ∀ᶠ R : ℕ in atTop, (r R : ℝ) ≤ A * (R * h R) * (1 + Real.log (1 / h R)) ^ p)
    (hX : ∀ᶠ R in atTop, P (X R) ∧ DependsOn (X R) (box (r R) : Set Site))
    (hstart : ∀ᶠ R : ℕ in atTop, ((R : ℝ) * h R) ^ 3 * prediction (X R) (r R) ≤
      C * (1 + Real.log (1 / h R)) ^ q)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ R : ℕ in atTop,
      (R : ℝ) ^ 3 * prediction (X R - L (X R) • U) ⌊ρ * R⌋₊ ≤ E * h R ^ (η / 2) := by
  obtain ⟨J, hJ, K, hK, helim⟩ := he
  obtain ⟨D, hD, hd⟩ := hpred
  refine hh.local_prediction (r := r) (t := fun R => K * r R) (p := p)
    (Y := fun R => X R - L (X R) • U) hε hη (mul_pos (Nat.cast_pos.mpr hK) hA)
    hC hD hJ ?_ ?_ ?_ hstart ?_ ρ hρ
  · filter_upwards [hr.eventually_gt_atTop 0] with R hR using ⟨hR, Nat.le_mul_of_pos_left _ hK⟩
  · filter_upwards [hsize] with R hR
    rw [Nat.cast_mul]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg K)
  · filter_upwards [hr.eventually hd, hX] with R hR hx k hk _
    exact hR _ hx.1 hx.2 k hk
  · filter_upwards [hr.eventually helim, hX] with R hR hx n hn M hm
    exact hR _ le_rfl (X R) hx.1 hx.2 M hm n hn


/-- The two-floor table and ceiled support used by the lattice response. -/
theorem local_report {X : ℕ → Observable} {α κ A C p q : ℝ}
    (he : UniformElimination P L U ε η) (hpred : PredictionComparison P)
    (hε : 0 ≤ ε) (hη : 0 < η) (hα : 0 < α) (hκ : 0 < κ)
    (hδ : (1 / 200 : ℝ) * (α / 20) * κ < 1) (hA : 0 < A) (hC : 0 < C) (hp : 0 ≤ p)
    (hX : ∀ᶠ R in atTop, P (X R) ∧
      DependsOn (X R) (box (reportRadius (reportScale α κ) A p R) : Set Site))
    (hstart : ∀ᶠ R : ℕ in atTop, ((R : ℝ) * reportScale α κ R) ^ 3 *
      prediction (X R) (reportRadius (reportScale α κ) A p R) ≤
      C * (1 + Real.log (1 / reportScale α κ R)) ^ q)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ R : ℕ in atTop, (R : ℝ) ^ 3 *
      prediction (X R - L (X R) • U) ⌊ρ * R⌋₊ ≤ E * reportScale α κ R ^ (η / 2) := by
  have hh := reportScale_bound hα hκ
  have ht := tendsto_reportScale_length hα hκ hδ
  refine he.local_prediction hpred hε hη hh (show 0 < 2 * A by positivity) hC
    (hh.tendsto_radius hA hp ht) (p := p) ?_ hX hstart ρ hρ
  simpa only [one_mul, Nat.cast_one] using hh.radius_upper hA hp ht 1

end UniformElimination

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
