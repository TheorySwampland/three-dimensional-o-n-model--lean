module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Log

/-!
# Suppression at a growing table size

For at most `L` scalar channels use a frequency cutoff `L^4` and
`L^18` ordered moments. The hypotheses accommodate a variable number
of channels and the two rounded scales of the lattice construction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Report

variable {m n : ℕ} {c B δ L : ℝ}

theorem power_step (h : 64 ≤ L) {a b : ℕ} (he : a < b) :
    64 * L ^ a ≤ L ^ b := by
  have hl : 1 ≤ L := by linarith
  calc
    _ ≤ L * L ^ a := mul_le_mul_of_nonneg_right h (by positivity)
    _ = L ^ (a + 1) := by ring
    _ ≤ _ := pow_le_pow_right₀ hl he

private theorem logarithm_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [Real.log_inv] at hl
  linarith

private theorem low_cost (h : 64 ≤ L) (hm : (m : ℝ) ≤ L) (hn : L ^ 18 ≤ (n : ℝ))
    (hc : 0 < c) (hl : 1 ≤ c * L) (hb : B ≤ L) :
    Real.exp (((m : ℝ) * L ^ 4) ^ 2 / c) * (1 + m * B) / (2 : ℝ) ^ n ≤
      Real.exp (-(L ^ 8) / 4) := by
  have hp : 1 ≤ L := by linarith
  have h₁ : ((m : ℝ) * L ^ 4) ^ 2 / c ≤ L ^ 11 := by
    rw [div_le_iff₀ hc]
    calc
      _ ≤ (L * L ^ 4) ^ 2 := by gcongr
      _ = L ^ 10 := by ring
      _ ≤ (c * L) * L ^ 10 := le_mul_of_one_le_left (by positivity) hl
      _ = L ^ 11 * c := by ring
  have h₂ : (m : ℝ) * B ≤ L ^ 2 :=
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m)).trans
      ((mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq (sq L).symm)
  have h₃ := mul_le_mul hn logarithm_two (by norm_num) (Nat.cast_nonneg n)
  have h₄ : 1 + m * B ≤ Real.exp (m * B) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ (Real.exp_pos _).le)
    (by positivity)).trans ?_

  have e₂ : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  rw [e₂, ← Real.exp_add, ← Real.exp_sub, Real.exp_le_exp]
  linarith only [h₁, h₂, h₃, power_step h (show 11 < 18 by decide),
    power_step h (show 2 < 18 by decide), power_step h (show 8 < 18 by decide),
    show 0 ≤ L ^ 18 by positivity]

private theorem middle_cost (h : 64 ≤ L) (hm : (m : ℝ) ≤ L)
    (hd : δ ≤ Real.exp (-(L ^ 12))) :
    Real.exp (m * L ^ 4) * δ ≤ Real.exp (-(L ^ 8) / 4) := by
  refine (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hp : 0 ≤ L := by linarith
  have hi := mul_le_mul_of_nonneg_right hm (show 0 ≤ L ^ 4 by positivity)
  linarith only [hi, power_step h (show 5 < 12 by decide),
    power_step h (show 8 < 12 by decide), show 0 ≤ L ^ 12 by positivity]

private theorem tail_cost (h : 64 ≤ L) (hm : (m : ℝ) ≤ L) :
    m * Real.exp (-((L ^ 4) ^ 2) / 2) ≤ Real.exp (-(L ^ 8) / 4) := by
  have he : (m : ℝ) ≤ Real.exp L :=
    hm.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp L))
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [power_step h (show 1 < 8 by decide), h]

theorem error_scale (h : 64 ≤ L) (hm : (m : ℝ) ≤ L) (hn : L ^ 18 ≤ (n : ℝ))
    (hc : 0 < c) (hl : 1 ≤ c * L) (hb : B ≤ L) (hd : δ ≤ Real.exp (-(L ^ 12))) :
    error m n c B (L ^ 4) δ ≤ Real.exp (-(L ^ 8) / 8) := by
  calc
    _ ≤ 7 * Real.exp (-(L ^ 8) / 4) := by
      unfold error allowance
      linarith only [low_cost h hm hn hc hl hb, middle_cost h hm hd, tail_cost h hm]
    _ ≤ Real.exp (L ^ 8 / 8) * Real.exp (-(L ^ 8) / 4) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact le_trans (by linarith only [h, power_step h (show 1 < 8 by decide)])
        (Real.add_one_le_exp _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem log_scale {Y : ℝ} (h : 64 ≤ L) (hm : (m : ℝ) ≤ L) (hn : L ^ 18 ≤ (n : ℝ))
    (hc : 0 < c) (hl : 1 ≤ c * L) (hb : B ≤ L) (hd : δ ≤ Real.exp (-(L ^ 12)))
    (hy : Y ≤ L ^ 4) :
    Real.exp (Y + m * B) * error m n c B (L ^ 4) δ ≤ Real.exp (-(L ^ 7)) := by
  refine (mul_le_mul_of_nonneg_left (error_scale h hm hn hc hl hb hd)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hp : 1 ≤ L := by linarith
  have h₂ : (m : ℝ) * B ≤ L ^ 2 :=
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m)).trans
      ((mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq (sq L).symm)
  linarith only [h₂, hy, power_step h (show 4 < 8 by decide),
    power_step h (show 2 < 8 by decide), power_step h (show 7 < 8 by decide),
    show 0 ≤ L ^ 8 by positivity]

/-- One comparison, with no restriction on the ambient report. -/
structure Comparison {I : Type} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]
    (ν : ProbabilityMeasure Ω) (S T : I → Ω → ℝ) (L : ℝ) : Prop where
  large : 64 ≤ L
  size : (Fintype.card I : ℝ) ≤ L
  control : ∃ c B, 0 < c ∧ 1 ≤ c * L ∧ 0 ≤ B ∧ B ≤ L ∧
    (∀ i, Posterior.Controlled ν c B (S i)) ∧ (∀ i, Posterior.Controlled ν c B (T i))
  agreement : ∃ (n : ℕ) (δ : ℝ), L ^ 18 ≤ (n : ℝ) ∧ 0 ≤ δ ∧ δ ≤ Real.exp (-(L ^ 12)) ∧
    Moments ν S T n δ

variable {I : Type} [Fintype I] {Ω : Type*} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}

theorem Comparison.evidence {S T : I → Ω → ℝ} (h : Comparison ν S T L) (y : I → ℝ) :
    |Report.evidence ν S y - Report.evidence ν T y| ≤ Real.exp (-(L ^ 8) / 8) := by
  obtain ⟨c, B, hc, hl, hB, hb, hs, ht⟩ := h.control
  obtain ⟨n, δ, hn, hd, hu, H⟩ := h.agreement
  exact (H.evidence_bound hd hc hB hs ht (show 0 ≤ L ^ 4 by positivity) y).trans
    (error_scale h.large h.size hn hc hl hb hu)

theorem Comparison.log {S T : I × Fin 2 → Ω → ℝ} (h : Comparison ν S T L)
    {y : I × Fin 2 → ℝ} (hy : ∑ i, (y i)^2 ≤ L ^ 4) :
    |Real.log (Posterior.marginal ν S y) - Real.log (Posterior.marginal ν T y)| ≤
      Real.exp (-(L ^ 7)) := by
  obtain ⟨c, B, hc, hl, hB, hb, hs, ht⟩ := h.control
  obtain ⟨n, δ, hn, hd, hu, H⟩ := h.agreement
  exact (H.log_marginal hd hc hB hs ht (show 0 ≤ L ^ 4 by positivity) y).trans
    (log_scale h.large h.size hn hc hl hb hu hy)

end Report

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
