module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Product
import Mathlib.Tactic

/-! Translation of a family of central radii and the extra displacement
of small leaf radii. Only the selected leaves incur the factor two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate

open MeasureTheory Finset
open Four.Normal (radial)
open scoped ENNReal

variable {I : Type} {δ ε : ℝ}

theorem measurable_leaves [DecidableEq I] (δ ε : ℝ) (S : Finset I) :
    Measurable (leaves δ ε S) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases hi : i ∈ S
  · simp only [leaves, ite_eq_left hi]
    exact (measurable_leaf δ ε).comp (measurable_pi_apply i)
  simp only [leaves, ite_eq_right hi]
  exact measurable_pi_apply i

theorem map_shift_pi [Fintype I] {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Measure.pi fun _ : I => radial).map (fun x i => x i + d i) ≤
      Measure.pi fun _ : I => radial := by
  let g (i : I) (r : ℝ) := r + d i
  have hg (i : I) : Measurable (g i) := measurable_id.add_const _
  have h (i : I) : radial.map (g i) ≤ (1 : ℝ≥0∞) • radial := by
    rw [one_smul]
    exact map_shift (hd i)
  simpa only [prod_const_one, one_smul] using map_pi_le (μ := fun _ : I => radial)
    (c := fun _ => 1) hg (fun _ => ENNReal.one_ne_top) h

theorem map_leaves [Fintype I] [DecidableEq I] (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (S : Finset I) :
    (Measure.pi fun _ : I => radial).map (leaves δ ε S) ≤
      (2 : ℝ≥0∞) ^ S.card • Measure.pi fun _ : I => radial := by
  let g (i : I) (r : ℝ) := if i ∈ S then leaf δ ε r else r
  let c (i : I) : ℝ≥0∞ := if i ∈ S then 2 else 1
  have hg (i : I) : Measurable (g i) := by
    by_cases hi : i ∈ S
    · simpa only [g, ite_eq_left hi] using measurable_leaf δ ε
    simp only [g, ite_eq_right hi]
    exact measurable_id
  have hc (i : I) : c i ≠ ⊤ := by unfold c; split_ifs <;> norm_num
  have h (i : I) : radial.map (g i) ≤ c i • radial := by
    by_cases hi : i ∈ S
    · simpa only [g, c, ite_eq_left hi] using map_leaf hδ hε
    simp [g, c, hi]
  have hp : ∏ i, c i = (2 : ℝ≥0∞) ^ S.card := by
    unfold c
    rw [prod_ite_mem univ S (fun _ => 2), univ_inter, prod_const]
  rw [← hp]
  exact map_pi_le (μ := fun _ : I => radial) hg hc h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate
end
