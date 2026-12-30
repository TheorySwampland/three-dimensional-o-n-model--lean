module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Split.Height
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The price of fixing the heights is paid once per original
tile. It is independent of how the rows will later be distributed
among smaller tiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Split

open MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Letter.Piece (Heights Row Vector Index read continuous_read table continuous_table)
open Recovery.Letter.Quantize (Plan)
open Recovery.Layer.Match.Stair (Region)
open Draw (grid read_moment)
local notation "Ω" => SpinConfiguration 2

private theorem table_close (q r : ℕ) (m : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ d > (0:ℝ), ∀ e e' : Heights q, dist e e' < d → ∀ u : Vector q r,
      ‖table q r m u e - table q r m u e'‖ ≤ a * ‖u‖ := by
  let f := fun e : Heights q => fun j : Index q => Real.sqrt (m * (1 + (e j : ℝ)))
  have hf : Continuous f := continuous_pi fun j => (continuous_const.mul
    (continuous_const.add (continuous_subtypeVal.comp (continuous_apply j)))).sqrt
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) a ha
  refine ⟨d,hd,fun e e' hdist u => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_⟩
  have hs : ‖f e - f e'‖ ≤ a := (dist_eq_norm _ _).symm.trans_le (h hdist).le
  rw [Pi.sub_apply,table,table,← sub_mul,norm_mul]
  exact mul_le_mul ((norm_le_pi_norm (f e - f e') k.1.1).trans hs)
    (norm_le_pi_norm u k) (norm_nonneg _) ha.le

def Frozen {q : ℕ} {H : Type} [MeasurableSpace H] [Fintype H] [MeasurableSingletonClass H]
    (P : Plan H (volume : Measure (Heights q))) (ν : ProbabilityMeasure Ω)
    (r : ℕ) (m δ : ℝ) : Prop :=
  ∀ {μ : ProbabilityMeasure Ω} {c i : Site} {L : ℕ}, Region μ c L i →
    (∫ σ, (grid P ν c L r m).distance (frozen P ν c L r m) i σ ∂μ.toMeasure) ≤ δ

theorem freeze_cost (q r : ℕ) (m : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d > (0:ℝ), ∀ {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
      {P : Plan H (volume : Measure (Heights q))} {R : ℝ}, P.Accurate R d →
      ∀ {ν : ProbabilityMeasure Ω}, IsFreeBoundaryState betaChi ν → Frozen P ν r m δ := by
  let C := Recovery.Letter.Quantize.Shift.constant (Row q r)
  let N : ℝ := Fintype.card (Row q r × Fin 2)
  have hC : 0 < C := Recovery.Letter.Quantize.Shift.constant_pos _
  have hN : 0 < N + 1 := by unfold N; positivity
  let a := δ/C/(N+1)
  have ha : 0 < a := div_pos (div_pos hδ hC) hN
  obtain ⟨d,hd,he⟩ := table_close q r m ha
  refine ⟨d,hd,?_⟩
  intro H _ _ _ P R hp ν hν μ c i L hμ
  let X := read ν c L q r i
  let A := grid P ν c L r m
  let B := frozen P ν c L r m
  have hi := (continuous_read ν c L q r i).norm.integrable_of_hasCompactSupport
    (μ := μ.toMeasure) (.of_compactSpace _)
  refine (integral_mono ((A.distance_test B i).integrable μ.toMeasure)
    ((hi.const_mul a).const_mul C) (fun σ => ?_)).trans ?_
  · have hF : Measurable (table q r m (X σ)) :=
      (continuous_table q r m).measurable.comp measurable_prodMk_left
    have hG : Measurable (freeze P r m (X σ)) :=
      (freeze_measurable P r m).comp measurable_prodMk_left
    exact (P.partition _).variation hF hG fun e => he _ _ (level_close P hp e) (X σ)
  rw [integral_const_mul,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((read_moment hν hμ q r).trans
    (le_add_of_nonneg_right zero_le_one)) ha.le) hC.le).trans_eq ?_
  change C * (a * (N+1)) = δ
  rw [show a = δ/C/(N+1) from rfl,div_mul_cancel₀ _ hN.ne',mul_div_cancel₀ _ hC.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Split
end
