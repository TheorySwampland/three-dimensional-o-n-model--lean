module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Weight.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform convergence on each budget range suffices for convergence
of the weighted table at every strictly positive width. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Weight

open Filter Set
open scoped Topology

variable {A B C₀ C η : ℝ}

theorem amplitude_le_on_budget (A B C R : ℝ) :
    ∃ K > (0 : ℝ), ∀ ω : Graph A B, cost ω ≤ R → amplitude C ω ≤ K := by
  let a (s : Shape) := (C⁻¹) ^ endpoints s * B ^ (10 * marks s)
  obtain ⟨D, hD⟩ := ((Compact.finite_budget_shapes B R).image a).bddAbove
  refine ⟨max 1 D, zero_lt_one.trans_le (le_max_left _ _), fun ω hω => ?_⟩
  exact (hD ⟨ω.1, ⟨ω.2.val, hω⟩, rfl⟩).trans (le_max_right _ _)

theorem tendsto {I : Type*} {l : Filter I}
    (hC₀ : 0 < C₀) (hC : C₀ ≤ C) (hB : 1 ≤ B) (hη : 0 < η)
    (U : I → Graph A B → ℝ) (V : Graph A B → ℝ)
    (hU : ∀ i, Measurable (U i)) (hV : Measurable V)
    (bU : ∀ i, Bound C₀ (U i)) (bV : Bound C₀ V)
    (h : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ ω, cost ω ≤ R → |U i ω - V ω| ≤ ε) :
    Tendsto (fun i => table hC₀ hC hB hη.le (U i) (hU i) (bU i)) l
      (𝓝 (table hC₀ hC hB hη.le V hV bV)) := by
  let X (i : I) := table hC₀ hC hB hη.le (U i) (hU i) (bU i)
  let Y := table hC₀ hC hB hη.le V hV bV
  change Tendsto X l (𝓝 Y)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let R := -Real.log (ε / 4) / η
  have hR : Real.exp (-η * R) = ε / 4 := by
    rw [show -η * R = Real.log (ε / 4) by dsimp [R]; field_simp,
      Real.exp_log (by positivity)]
  obtain ⟨K, hK, hhead⟩ := amplitude_le_on_budget A B C R
  filter_upwards [h R (ε / (2 * K)) (by positivity)] with i hi
  rw [dist_eq_norm]
  refine ((Table.norm_le (show 0 ≤ ε / 2 by positivity)).mpr fun ω => ?_).trans_lt (by linarith)
  have hsub : (X i - Y) ω = X i ω - Y ω := by
    simpa only [Table.eval_apply] using (Table.eval ω).map_sub (X i) Y
  rw [hsub]
  by_cases hω : cost ω ≤ R
  · have he : Real.exp (-η * cost ω) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (cost_nonneg ω))
    have ha : 0 ≤ amplitude C ω := amplitude_nonneg (hC₀.le.trans hC) (zero_le_one.trans hB) ω
    have hw : weight C η ω ≤ K :=
      (mul_le_of_le_one_right ha he).trans (hhead ω hω)
    change ‖weight C η ω * U i ω - weight C η ω * V ω‖ ≤ ε / 2
    rw [← mul_sub, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (weight_nonneg (hC₀.le.trans hC) (zero_le_one.trans hB) ω)]
    calc
      _ ≤ K * (ε / (2 * K)) := mul_le_mul hw (hi ω hω) (abs_nonneg _) hK.le
      _ = ε / 2 := by field_simp
  · have he : Real.exp (-η * cost ω) ≤ ε / 4 :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_not_ge hω)
        (neg_nonpos.mpr hη.le))).trans_eq hR
    calc
      _ ≤ ‖X i ω‖ + ‖Y ω‖ := norm_sub_le _ _
      _ ≤ Real.exp (-η * cost ω) + Real.exp (-η * cost ω) := by
        exact add_le_add
          ((Real.norm_eq_abs _).le.trans (abs_weight_mul_le hC₀ hC hB (bU i) ω))
          ((Real.norm_eq_abs _).le.trans (abs_weight_mul_le hC₀ hC hB bV ω))
      _ ≤ ε / 2 := by linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Weight
