module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Comparison

/-! Uniform stability of the free box estimate under changes of
the positive letter table. Only single-tile mean errors enter the
hypothesis, even for a terminal word of arbitrarily large size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Sensor

open MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Change (free)
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {c : Site} {L n : ℕ} {V : Finset Site} {P Q : Sensor A c L} {δ ε : ℝ}

theorem average_le (P Q : Sensor A c L) (n : ℕ) (v : Site) :
    (∫ σ, P.average n v σ ∂(free c L v).toMeasure) ≤
      (∫ σ, Q.average n v σ ∂(free c L v).toMeasure) +
        Change.factor * ∫ σ, P.discrepancy Q n v σ ∂(free c L v).toMeasure := by
  let μ := (free c L v).toMeasure
  obtain ⟨a⟩ := (P.read (exterior 0) v).nonempty
  have hi (T : Sensor A c L) (w : LocalWord A n v) (_ : w ∈ Finset.univ) :
      Integrable (fun σ => (T.slice n v σ).mass w * T.localError v (pad a w) σ) μ :=
    ((T.slice_test w).mul (T.localError_test v (pad a w))).integrable μ
  have hd (w : LocalWord A n v) (_ : w ∈ Finset.univ) :
      Integrable (fun σ => |(P.slice n v σ).mass w - (Q.slice n v σ).mass w|) μ :=
    (((P.slice_test w).integrable μ).sub ((Q.slice_test w).integrable μ)).abs
  simp_rw [P.average_slice a,Q.average_slice a,P.likelihood_slice,Q.likelihood_slice,discrepancy]
  rw [integral_finsetSum _ (hi P),integral_finsetSum _ (hi Q),integral_finsetSum _ hd,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  have h := Change.mark_change c L v (P.restricted_measurable (pad a w) v)
    (Q.restricted_measurable (pad a w) v) (P.restricted_local (pad a w) v)
    (Q.restricted_local (pad a w) v)
  simp_rw [P.likelihood_slice,Q.likelihood_slice] at h
  exact h

theorem Close.small (h : P.Close Q V δ) (hd : 0 ≤ δ)
    (hq : Q.Small n V ε) : P.Small n V (ε + Change.factor * (((box 3).card : ℝ) * δ)) := by
  intro v hv
  exact (P.average_le Q n v).trans (add_le_add (hq v hv)
    (mul_le_mul_of_nonneg_left (h.discrepancy_le hd n hv) Change.factor_pos.le))

theorem stable (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {A : Type} [Fintype A] [MeasurableSpace A]
      [MeasurableSingletonClass A] {c : Site} {L n : ℕ} {V : Finset Site}
      {P Q : Sensor A c L}, P.Close Q V d → Q.Small n V (ε / 2) → P.Small n V ε := by
  let C : ℝ := 1 + Change.factor * (box 3).card
  have hf := Change.factor_pos
  have hC : 0 < C := by unfold C; positivity
  let d := ε / 2 / C
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,?_⟩
  intro A _ _ _ c L n V P Q hc hq v hv
  refine (hc.small hd.le hq v hv).trans ?_
  have he : C * d = ε / 2 := mul_div_cancel₀ _ hC.ne'
  unfold C at he
  linarith only [he,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Sensor
end
