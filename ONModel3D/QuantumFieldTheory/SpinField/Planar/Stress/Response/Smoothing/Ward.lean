module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Smoothing.Sum

/-! Removing convolution in the lattice Ward pairing. Magnetic smoothing
costs seven powers of the report spacing. Even after the local quadratic
stress bound one retains four powers up to logarithms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Smoothing

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open ContactGrid QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian
open OrderedPhase.Wick (abs_integral_mul_le_sqrt)


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {b : Spacing} {f g : RealTest}

variable {Q : Microscopic} {h : ℕ → ℝ} {a δ : ℝ}

def response (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Q : Microscopic) (n : ℕ) (u : Test) (r : ℝ) : ℝ :=
  evaluate ν (Q n) (strain (velocity u.stream)) (mesh n)
    (pair z (mesh n) u.left u.right u.compact_left u.compact_right r)

def translation (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (b : Spacing) (u : Test) (r : ℝ) : ℝ :=
  -u.speed * ∫ σ, pair z b (axisDerivative 0 u.left) u.right
    (compact_axisDerivative 0 u.compact_left) u.compact_right r σ ∂ν.toMeasure

theorem response_zero (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Q : Microscopic) (n : ℕ) (u : Test) :
    response ν z Q n u 0 = Cell.response ν z Q n u := by
  rw [response, pair_zero]
  rfl

theorem translation_zero (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (b : Spacing) (u : Test) :
    translation ν z b u 0 = Cell.translation ν z b u := by
  rw [translation, pair_zero]
  rfl

theorem translation_error (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ) (u : Test) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ r : ℝ, |r| ≤ 1 →
      |translation ν z (mesh n) u r - Cell.translation ν z (mesh n) u| ≤ C * |r| ^ 7 := by
  have hf := compact_axisDerivative 0 u.compact_left
  obtain ⟨D, hD, he⟩ := pair_error hν hS hl hf u.compact_right
  refine ⟨|u.speed| * D, by positivity, ?_⟩
  filter_upwards [he] with n hn r hr
  let F (t : ℝ) := pair z (mesh n) (axisDerivative 0 u.left) u.right hf u.compact_right t
  have hc (t : ℝ) : Continuous (F t) := pair_continuous hS z _ _ _ _
  have hi (t : ℝ) := (hc t).integrable_of_hasCompactSupport (μ := ν.toMeasure)
    (.of_compactSpace _)
  have hi' : Integrable (fun σ => (F r σ - F 0 σ) ^ 2) ν.toMeasure :=
    (((hc r).sub (hc 0)).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← translation_zero, translation, translation, ← mul_sub, abs_mul, abs_neg, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← integral_sub (hi r) (hi 0)]
  have h := abs_integral_mul_le_sqrt (f := fun σ => F r σ - F 0 σ)
    (g := fun _ => (1 : ℝ)) hi' (by simp)
  simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one] at h
  exact h.trans (hn r hr)

theorem response_error (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ) (hh : ReportScaleBound h a δ)
    (hQ : Mesh.CellMoment ν h Q) (u : Test) :
    ∃ C q : ℝ, 0 < C ∧ 0 ≤ q ∧ ∀ᶠ n in atTop,
      |response ν z Q n u (h n) - Cell.response ν z Q n u| ≤
        C * h n ^ 4 * (1 + Real.log (1 / h n)) ^ q := by
  obtain ⟨D, q, hD, hq, hd⟩ := hQ
  obtain ⟨E, hE, he⟩ := pair_error hν hS hl u.compact_left u.compact_right
  have hA := strain_isWindow (velocity_compact u.compact_stream)
  obtain ⟨R, hR, hmass⟩ := bounded_mass hA
  refine ⟨R * D * E, q, by positivity, hq, ?_⟩
  filter_upwards [he, hd, hh.positive, hh.tendsto_zero.eventually_le_const zero_lt_one]
    with n hn hdn hp hu
  let B := D * (h n)⁻¹ ^ 3 * (1 + Real.log (1 / h n)) ^ q
  have hm : OriginBound ν (Q n) B := hdn
  have hb : 0 ≤ B := (Real.sqrt_nonneg _).trans (hm 0 0).2
  have hc := pair_continuous hS z (mesh n) u.compact_left u.compact_right
  rw [← response_zero]
  refine (evaluate_error hν hm hA (mesh n) (hc (h n)) (hc 0)).trans ?_
  have ht := hn (h n) (by rwa [abs_of_pos hp])
  refine (mul_le_mul (hmass n) (mul_le_mul_of_nonneg_left ht hb)
    (mul_nonneg hb (Real.sqrt_nonneg _)) hR.le).trans_eq ?_
  rw [abs_of_pos hp]
  unfold B
  field_simp

theorem tendsto_response_error (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ) (hh : ReportScaleBound h a δ)
    (hQ : Mesh.CellMoment ν h Q) (u : Test) :
    Tendsto (fun n => response ν z Q n u (h n) - Cell.response ν z Q n u)
      atTop (𝓝 0) := by
  obtain ⟨C, q, hC, _, hbound⟩ := response_error hν hS hl hh hQ u
  have he := hh.absorb (by norm_num : 0 < (4 : ℝ)) q
  have ht := (hh.tendsto_zero.pow 2).const_mul C
  rw [zero_pow (by norm_num : 2 ≠ 0), mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hbound, he] with n hn ha
  rw [Real.norm_eq_abs]
  refine hn.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  norm_num at ha ⊢
  exact ha

theorem tendsto_translation_error (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ) (hh : ReportScaleBound h a δ) (u : Test) :
    Tendsto (fun n => translation ν z (mesh n) u (h n) - Cell.translation ν z (mesh n) u)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := translation_error hν hS hl u
  have ht := (hh.tendsto_zero.abs.pow 7).const_mul C
  rw [abs_zero, zero_pow (by norm_num : 7 ≠ 0), mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hbound, hh.positive, hh.tendsto_zero.eventually_le_const zero_lt_one]
    with n hn hp hu
  rw [Real.norm_eq_abs]
  exact hn (h n) (by rwa [abs_of_pos hp])

/-- In this version both magnetic legs are still smoothed by the radial
probe. No estimate has to be supplied for the removal of that smoothing. -/
def WardLimit (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Q : Microscopic) (h : ℕ → ℝ) : Prop :=
  ∀ u, Tendsto (fun n => response ν z Q n u (h n) - translation ν z (mesh n) u (h n))
    atTop (𝓝 0)

theorem WardLimit.cell (hw : WardLimit ν z Q h) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : HasFieldLimit atBot (law ν S z) μ)
    (hh : ReportScaleBound h a δ) (hQ : Mesh.CellMoment ν h Q) :
    Cell.WardLimit ν z Q := by
  intro u
  have he := (hw u).sub ((tendsto_response_error hν hS hl hh hQ u).sub
    (tendsto_translation_error hν hS hl hh u))
  rw [sub_zero, sub_zero] at he
  refine he.congr fun n => ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Smoothing
end
