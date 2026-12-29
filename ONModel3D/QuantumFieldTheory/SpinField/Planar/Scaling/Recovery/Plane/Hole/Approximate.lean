module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Dense
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Refresh.Risk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite unit readings preserve both squared readings and strong
approximation on a measure-preserving coupling. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Approximate

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Scaling.Equator.Plane (measurable_word)
open Recovery.Block.Refresh (square_integrable)
open scoped Topology

variable (ν : ProbabilityMeasure (SpinConfiguration 2))

private theorem measurable_value (r : Reading) : Measurable r.value := by
  have hread : Measurable (readPattern r.s) :=
    Measurable.of_eval fun i => measurable_pi_apply (i : Scaling.Equator.Plane.Bit)
  exact (measurable_of_countable r.f).comp (hread.comp measurable_word)

private theorem bounded_sq_sub {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (a^2-b^2)^2 ≤ 4*(a-b)^2 := by
  have h : |a+b| ≤ (2:ℝ) := (abs_add_le _ _).trans (by linarith only [ha, hb])
  have hs : (a+b)^2 ≤ 4 := by
    rw [← sq_abs (a+b)]
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by norm_num)
  rw [show (a^2-b^2)^2 = (a+b)^2*(a-b)^2 by ring]
  exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

theorem sequence {W : ℕ → SpinConfiguration 2 → ℝ}
    (hw : ∀ n, Measurable[Recovery.Plane.face] (W n))
    (hb : ∀ n σ, |W n σ| ≤ 1) :
    ∃ r : ℕ → Reading,
      Tendsto (fun n => ∫ σ, ((r n).value σ-W n σ)^2 ∂ν.toMeasure) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ σ, ((r n).sq.value σ-(W n σ)^2)^2 ∂ν.toMeasure) atTop (𝓝 0) := by
  have h (n : ℕ) := Dense.approximate ν
    (ε := 1/((n:ℝ)+1)) (by positivity) (hw n) (hb n)
  choose r hr using h
  refine ⟨r, ?_, ?_⟩
  · exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hr
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hbound (n : ℕ) :
      (∫ σ, ((r n).sq.value σ-(W n σ)^2)^2 ∂ν.toMeasure) ≤ 4*(1/((n:ℝ)+1)) := by
    have hi := square_integrable (μ := ν.toMeasure) (measurable_value (r n))
      ((hw n).mono Recovery.Plane.face_le le_rfl) (fun _ => (r n).le_one _) (hb n)
    calc
      _ ≤ ∫ σ, 4*((r n).value σ-W n σ)^2 ∂ν.toMeasure := by
        refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hi.const_mul 4)
          (.of_forall fun σ => ?_)
        simpa only [Reading.value_sq] using
          bounded_sq_sub (a := (r n).value σ) ((r n).le_one _) (hb n σ)
      _ = 4*(∫ σ, ((r n).value σ-W n σ)^2 ∂ν.toMeasure) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hr n) (by norm_num)
  exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hbound
    (by simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4)

theorem coupled {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {π : ℕ → Ξ → SpinConfiguration 2} (hπ : ∀ i, MeasurePreserving (π i) ρ ν.toMeasure)
    {W : ℕ → SpinConfiguration 2 → ℝ} (hw : ∀ i, Measurable[Recovery.Plane.face] (W i))
    (hb : ∀ i σ, |W i σ| ≤ 1) (h : Lp ℝ 2 ρ) {r : ℕ → Reading}
    (hr : Tendsto (fun i => ∫ σ, ((r i).value σ-W i σ)^2 ∂ν.toMeasure) atTop (𝓝 0))
    (hh : Tendsto (fun i => ∫ ξ, (W i (π i ξ)-h ξ)^2 ∂ρ) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ ξ, ((r i).value (π i ξ)-h ξ)^2 ∂ρ) atTop (𝓝 0) := by
  let A (i : ℕ) (σ : SpinConfiguration 2) := ((r i).value σ-W i σ)^2
  let B (i : ℕ) (ξ : Ξ) := (W i (π i ξ)-h ξ)^2
  have hm (i : ℕ) : Measurable (W i) := (hw i).mono Recovery.Plane.face_le le_rfl
  have hA (i : ℕ) : Integrable (A i) ν.toMeasure :=
    square_integrable (measurable_value (r i)) (hm i) (fun _ => (r i).le_one _) (hb i)
  have hmap (i : ℕ) : (∫ ξ, A i (π i ξ) ∂ρ) = ∫ σ, A i σ ∂ν.toMeasure := by
    rw [← (hπ i).map_eq]
    exact (integral_map (hπ i).aemeasurable (by rw [(hπ i).map_eq]; exact (hA i).aestronglyMeasurable)).symm
  have hbound (i : ℕ) : (∫ ξ, ((r i).value (π i ξ)-h ξ)^2 ∂ρ) ≤
      2*(∫ σ, A i σ ∂ν.toMeasure) + 2*(∫ ξ, B i ξ ∂ρ) := by
    have hiA : Integrable (fun ξ => A i (π i ξ)) ρ :=
      (hπ i).integrable_comp_of_integrable (hA i)
    have hiW : MemLp (W i) 2 ν.toMeasure :=
      MemLp.of_bound (hm i).aestronglyMeasurable 1 (.of_forall fun σ => by
        simpa only [Real.norm_eq_abs] using hb i σ)
    have hiDiff := (hiW.comp_measurePreserving (hπ i)).sub (Lp.memLp h)
    have hiB : Integrable (B i) ρ := hiDiff.integrable_sq
    calc
      _ ≤ ∫ ξ, 2*A i (π i ξ) + 2*B i ξ ∂ρ := by
        refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
          ((hiA.const_mul 2).add (hiB.const_mul 2)) (.of_forall fun ξ => ?_)
        dsimp only [A, B]
        nlinarith only [sq_nonneg ((r i).value (π i ξ)-2*W i (π i ξ)+h ξ)]
      _ = _ := by
        rw [integral_add (hiA.const_mul 2) (hiB.const_mul 2), integral_const_mul,
          integral_const_mul, hmap]
  exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hbound
    (by simpa only [mul_zero, add_zero] using (hr.const_mul 2).add (hh.const_mul 2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Approximate
end
