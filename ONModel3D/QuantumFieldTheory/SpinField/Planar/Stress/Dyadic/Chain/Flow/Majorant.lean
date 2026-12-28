module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Flow.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Flow.Expected

/-! # A common majorant independent of posterior normalization -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Flow

open Posterior

variable {Ω : Type} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}


variable {L t : ℝ} {I : Type} [Fintype I]

structure Majorant (ν : ProbabilityMeasure Ω) (L : ℝ) (D : Ω → ℝ) : Prop where
  large : 64 ≤ L
  floor : ∀ ω, L ^ 2 ≤ D ω
  power : ∃ G : Ω → ℝ, Integrable G ν.toMeasure ∧ (∀ ω, D ω ^ 18 ≤ G ω) ∧
    (∫ ω, G ω ∂ν.toMeasure) ≤ Real.exp (2 * L ^ 3)

omit [MeasurableSpace Ω] in
private theorem choose_max (X : I → Ω → ℝ) (L : ℝ) (ω : Ω) :
    ∃ r : ℝ, L ^ 2 ≤ r ∧ (∀ i, |X i ω| ≤ r) ∧
      r ^ 18 ≤ (L ^ 2) ^ 18 + ∑ i, |X i ω| ^ 18 := by
  by_cases h : ∀ i, |X i ω| ≤ L ^ 2
  · exact ⟨_, le_rfl, h, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)⟩
  push Not at h
  obtain ⟨i, hi⟩ := h

  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun u => |X u ω|)
    ⟨i, Finset.mem_univ i⟩
  refine ⟨|X j ω|, hi.le.trans (hj i (Finset.mem_univ _)), fun u => hj u (Finset.mem_univ _), ?_⟩
  exact le_add_of_nonneg_of_le (by positivity) (Finset.single_le_sum (f := fun u => |X u ω| ^ 18)
    (fun _ _ => by positivity) (Finset.mem_univ j))

private theorem major_cost (hl : 64 ≤ L) (hm : (Fintype.card I : ℝ) ≤ 64 * L) :
    (L ^ 2) ^ 18 + Fintype.card I * Real.exp (L ^ 3) ≤ Real.exp (2 * L ^ 3) := by
  have h₀ : 0 ≤ L := by linarith
  have he : L ^ 2 ≤ Real.exp (L ^ 2) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have h₁ : (L ^ 2) ^ 18 ≤ Real.exp (L ^ 3) := by
    refine (pow_le_pow_left₀ (sq_nonneg L) he _).trans ?_
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    norm_num
    linarith only [Report.power_step hl (show 2 < 3 by decide), sq_nonneg L]

  have h₂ : 1 + Fintype.card I ≤ Real.exp (L ^ 3) :=
    le_trans (by linarith only [Report.power_step hl (show 1 < 3 by decide), hm])
      (Real.add_one_le_exp _)
  refine (add_le_add h₁ le_rfl).trans ?_
  rw [← one_add_mul, two_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le

theorem majorant {X : I → Ω → ℝ} (hl : 64 ≤ L) (hm : (Fintype.card I : ℝ) ≤ 64 * L)
    (hx : ∀ i, Modest ν L (X i)) :
    ∃ D, Majorant ν L D ∧ ∀ i ω, |X i ω| ≤ D ω := by
  choose D hd he hz using choose_max X L
  have hi : Integrable (fun ω => ∑ i, |X i ω| ^ 18) ν.toMeasure :=
    integrable_finsetSum _ fun i _ => (hx i).1
  refine ⟨D, ⟨hl, hd, _, (integrable_const ((L ^ 2) ^ 18)).add hi, hz, ?_⟩, fun i ω => he ω i⟩
  rw [integral_add' (integrable_const _) hi, integral_finsetSum _ (fun i _ => (hx i).1),
    integral_const, probReal_univ, one_smul]
  refine le_trans (add_le_add le_rfl ((Finset.sum_le_sum fun i _ => (hx i).2).trans_eq ?_))
    (major_cost hl hm)
  simp

structure Ball (ν : ProbabilityMeasure Ω) (S : I → Ω → ℝ) (y : I → ℝ) (L : ℝ) : Prop where
  large : 64 ≤ L
  channels : (Fintype.card I : ℝ) ≤ L
  energy : ∑ i, (y i) ^ 2 ≤ L ^ 4
  control : ∃ c B, B ≤ L ∧ ∀ i, Controlled ν c B (S i)

variable {D : Ω → ℝ} {S T : I → Ω → ℝ} {y : I → ℝ}

theorem of_comparison (h : Report.Comparison ν S T L) (hy : ∑ i, (y i) ^ 2 ≤ L ^ 4) :
    Ball ν S y L := by
  obtain ⟨_, _, _, _, _, hb, hs, _⟩ := h.control
  exact ⟨h.large, h.size, hy, _, _, hb, hs⟩

theorem Ball.coordinate (h : Ball ν S y L) (i : I) : |y i| ≤ L ^ 2 := by
  have he : (y i) ^ 2 ≤ L ^ 4 :=
    (Finset.single_le_sum (f := fun j => (y j) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans h.energy
  nlinarith only [sq_abs (y i), he, abs_nonneg (y i), sq_nonneg L]

theorem Ball.mean (h : Ball ν S y L) (hm : Majorant ν L D) {Z : Ω → ℝ}
    (hz : Small Z (fun ω => D ω ^ 3) 6) :
    |posterior ν S y Z| ≤ allowance L := by
  obtain ⟨c, B, hb, hs⟩ := h.control
  obtain ⟨G, hi, he, hu⟩ := hm.power
  have ht : |∫ ω, Z ω * likelihood S y ω ∂ν.toMeasure| ≤ Real.exp (2 * L ^ 3) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hi ?_).trans hu
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (likelihood_pos _ _ _)]
    have hw := hz ω
    rw [← pow_mul] at hw
    exact (mul_le_of_le_one_right (abs_nonneg _) (likelihood_le_one _ _ _)).trans
      (hw.trans (he ω))
  have hd := Report.evidence_min hs y
  have hp : 1 ≤ L := by linarith only [h.large]

  change |(∫ ω, Z ω * likelihood S y ω ∂ν.toMeasure) / Report.evidence ν S y| ≤ _
  rw [abs_div, abs_of_pos ((Real.exp_pos _).trans_le hd)]
  refine (div_le_div₀ (Real.exp_pos _).le ht (Real.exp_pos _ ) hd).trans ?_
  rw [← Real.exp_sub, allowance, Real.exp_le_exp]
  have h₂ : (Fintype.card I : ℝ) * B ≤ L ^ 2 :=
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right h.channels (by positivity)).trans_eq (sq L).symm)
  linarith only [h₂, h.energy, Report.power_step h.large (show 3 < 4 by decide),
    Report.power_step h.large (show 2 < 4 by decide), show 0 ≤ L ^ 4 by positivity]

end Flow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
