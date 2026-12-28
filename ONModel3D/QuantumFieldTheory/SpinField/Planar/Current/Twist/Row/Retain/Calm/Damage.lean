module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.After

/-!
# Initial damage on a finite arrival graph

Conditioning on the starting vertex is harmless because depletion
only increases the damage. Summation over the panel recovers the
positive row mass in the normalization.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Relative (duration duration_pos)
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {p : ℝ}

section
variable {S : Arrival} {v : ℕ}

theorem measurable_fine : Measurable (S.fine ν p v) :=
  (continuous_harm ..).measurable.ennreal_ofReal

theorem fine_anti (hν : IsFreeBoundaryState betaChi ν) {r s : S.I → ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) : S.fine ν p v s ≤ S.fine ν p v r :=
  ENNReal.ofReal_le_ofReal (harm_anti _ hr hrs (duration_pos hν p v) _ _)

theorem total_fine (hν : IsFreeBoundaryState betaChi ν) (hq : 0 ≤ S.q) (hQ : S.q ≤ 1)
    (a : S.I) : (∑ b ∈ S.panel v, Marked.total S.graph S.q a b (S.fine ν p v)) =
      ENNReal.ofReal (outer S.graph S.q a (S.panel v)
        (harm S.graph (S.panel v) (S.panel v) (duration ν p v))) := by
  have hn (b) : ∀ᵐ t ∂Marked.law S.graph S.q a b,
      0 ≤ harm S.graph (S.panel v) (S.panel v) (duration ν p v) (t 0) :=
    (Marked.law_bound S.graph a b hq).mono fun _ ht =>
      harm_nonneg S.graph ht.1 (ht.2.trans hQ) (duration_pos hν p v) _ _
  have hs (b) : 0 ≤ see S.graph S.q a b
      (harm S.graph (S.panel v) (S.panel v) (duration ν p v)) :=
    integral_nonneg_of_ae (hn b)
  rw [outer, ENNReal.ofReal_sum_of_nonneg (fun b _ => hs b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Marked.law_total _ _ _ _ measurable_fine, see,
    ofReal_integral_eq_lintegral_ofReal (integrable_end S.graph hq a b
      (continuous_harm ..)) (hn b)]
  rfl

end

/-- The damage of the initial radii is small when the final damage is. -/
theorem state_harm (hν : IsFreeBoundaryState betaChi ν) {S : Arrival} {v : ℕ} (hS : S.Ready M v)
    {ε : ℝ} (hε : 0 ≤ ε) (he : S.Small ν p v ε) :
    harm S.graph (S.panel v) (S.panel v) (duration ν p v) S.q ≤ ε * Long.Margin.bulk ν v := by
  have hq := hS.nonneg
  have hb := (Long.Margin.bulk_pos hν v).le
  have hrow := hS.row_pos
  have h : S.loss ν p v ≤ ENNReal.ofReal (ε * Long.Margin.bulk ν v * S.row v) := he
  have ht : S.loss ν p v = ENNReal.ofReal (outer S.graph S.q S.a (S.panel v)
    (harm S.graph (S.panel v) (S.panel v) (duration ν p v))) :=
      total_fine hν hq hS.upper S.a
  rw [ht,ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hm : outer S.graph S.q S.a (S.panel v) (fun _ => harm S.graph (S.panel v) (S.panel v) (duration ν p v) S.q) ≤
      outer S.graph S.q S.a (S.panel v) (harm S.graph (S.panel v) (S.panel v) (duration ν p v)) :=
    Finset.sum_le_sum fun b _ => see_mono S.graph hq S.a b continuous_const (continuous_harm ..)
      fun r h₀ h₁ => harm_anti S.graph h₀ h₁ (duration_pos hν p v) _ _
  rw [outer_const S.graph hq] at hm
  have hrw : Chain.row S.graph S.q S.a (S.panel v) = S.row v := rfl
  rw [hrw] at hm
  refine le_of_mul_le_mul_left ?_ hrow
  linarith only [hm,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
