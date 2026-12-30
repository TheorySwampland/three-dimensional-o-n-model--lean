module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Draw.Copy
import Mathlib.Tactic.Positivity

/-! A sufficiently accurate finite grid reconstructs the projection
table in every ambient free volume. Refining the grid further
preserves the conclusion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Draw

open MeasureTheory Metric StatisticalMechanics NonGaussian
open Recovery.Letter (Sensor)
open Recovery.Letter.Quantize (Plan)
open Recovery.Letter.Piece (Heights Row Vector read table window continuous_read continuous_table)
open Recovery.Layer.Match.Stair (Region)
local notation "Ω" => SpinConfiguration 2

variable {q r : ℕ} {m δ : ℝ} {ν : ProbabilityMeasure Ω}
  {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
  (P : Plan H (volume : Measure (Heights q)))

def grid (ν : ProbabilityMeasure Ω) (c : Site) (L r : ℕ) (m : ℝ) :
    Sensor (P.Alphabet (Row q r × Fin 2)) c L :=
  (window ν c L q r).sensor P (continuous_table q r m).measurable

def Precise (ν : ProbabilityMeasure Ω) (r : ℕ) (m δ : ℝ) : Prop :=
  ∀ {μ : ProbabilityMeasure Ω} {c i : Site} {L : ℕ}, Region μ c L i →
    (∫ σ, (P.partition (Row q r × Fin 2)).loss (table q r m (read ν c L q r i σ))
      ∂μ.toMeasure) ≤ δ

variable {P}

def Precise.copy (h : Precise P ν r m δ) (c : Site) (L : ℕ) :
    Copy ν q r m δ (grid P ν c L r m) where
  E := Heights q
  π := volume
  height := id
  uniform := MeasurePreserving.id _
  decoder _ := (P.partition (Row q r × Fin 2)).decoder
  bound := fun hμ => h hμ

private theorem bounded (q r : ℕ) (m M : ℝ) (hδ : 0 < δ) :
    ∃ R d : ℝ, 0 < R ∧ 0 < d ∧
      ∀ {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
        {P : Plan H (volume : Measure (Heights q))}, P.Accurate R d →
      ∀ u : Vector q r, ‖u‖ ≤ M → (P.partition (Row q r × Fin 2)).loss (table q r m u) ≤ δ := by
  let B := ↥(closedBall (0 : Vector q r) M)
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let G : B → Heights q → Vector q r := fun u => table q r m u.val
  have hg : Continuous (Function.uncurry G) :=
    (continuous_table q r m).comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨R,d,hR,hd,h⟩ := Recovery.Letter.Quantize.uniform hg hδ
  refine ⟨R,d,hR,hd,?_⟩
  intro H _ _ _ P hp u hu
  exact h (P.partition _) hp.close ⟨u,mem_closedBall.mpr (by rwa [dist_zero_right])⟩

theorem grid_copy (q r : ℕ) (m : ℝ) (hδ : 0 < δ) :
    ∃ R d : ℝ, 0 < R ∧ 0 < d ∧
      ∀ {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
        {P : Plan H (volume : Measure (Heights q))}, P.Accurate R d →
      ∀ {ν : ProbabilityMeasure Ω}, IsFreeBoundaryState betaChi ν → Precise P ν r m δ := by
  let K : ℝ := Fintype.card (Row q r × Fin 2)
  let M := (2*K+1)/(δ/2)
  have hM : 0 < M := by unfold M K; positivity
  have hK : 2 / M * K ≤ δ/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hM]
    unfold M
    rw [mul_div_cancel₀ _ (half_pos hδ).ne']
    exact le_add_of_nonneg_right zero_le_one
  obtain ⟨R,d,hR,hd,h⟩ := bounded q r m M (half_pos hδ)
  refine ⟨R,d,hR,hd,?_⟩
  intro H _ _ _ P hp ν hν μ c i L hμ
  let X := read ν c L q r i
  have hi := ((continuous_read ν c L q r i).norm.integrable_of_hasCompactSupport
    (μ := μ.toMeasure) (.of_compactSpace _)).const_mul (2/M)
  refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    ((integrable_const (δ/2)).add hi) ?_).trans ?_
  · refine .of_forall fun σ => ?_
    change (P.partition _).loss (table q r m (X σ)) ≤ δ/2 + 2/M * ‖X σ‖
    by_cases hx : ‖X σ‖ ≤ M
    · exact (h hp _ hx).trans (le_add_of_nonneg_right (by positivity))
    have h' := mul_le_mul_of_nonneg_left (le_of_not_ge hx) (show 0 ≤ 2 / M by positivity)
    rw [div_mul_cancel₀ _ hM.ne'] at h'
    have hm : Measurable (table q r m (X σ)) :=
      (continuous_table q r m).measurable.comp measurable_prodMk_left
    exact (((P.partition _).loss_max hm).trans h').trans (le_add_of_nonneg_left (half_pos hδ).le)
  rw [integral_add' (integrable_const (δ/2)) hi,integral_const,probReal_univ,one_smul,
    integral_const_mul]
  exact (add_le_add le_rfl ((mul_le_mul_of_nonneg_left (read_moment hν hμ q r)
    (by positivity)).trans hK)).trans_eq (add_halves δ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Draw
end
