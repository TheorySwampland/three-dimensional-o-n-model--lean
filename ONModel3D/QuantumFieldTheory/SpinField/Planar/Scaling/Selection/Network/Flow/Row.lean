module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Shell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! The response as an integral of shells. There is no period correction in
the integral, since the measured table is already corrected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Filter MeasureTheory
open Chart.Phase (paid folded geometric)
open scoped Topology

variable {Ω G V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {cost : Ω → ℝ} {nonneg : ∀ ω, 0 ≤ cost ω} {measurable : Measurable cost}

theorem paid_zero [NormedAddCommGroup V] [NormedSpace ℝ V] (Y : G →L[ℝ] V) (M : G →L[ℝ] G) :
    paid Y M 0 = 0 := by
  change -(Y.comp (∑ i ∈ Finset.range 0, (1+M)^i)) = 0
  rw [Finset.sum_range_zero,ContinuousLinearMap.comp_zero,neg_zero]

theorem folded_zero [NormedAddCommGroup V] [NormedSpace ℝ V] (Y : G →L[ℝ] V) (M : G →L[ℝ] G) :
    folded Y M 0 = Y := by
  change Y.comp ((1+M)^0) = Y
  rw [pow_zero]
  exact ContinuousLinearMap.comp_id Y

/-- A response with some room in its width is an integral of its shells.
The shells belong to the smaller width and carry no period. -/
def insertion {u v w : ℝ} (hv : v < w) (hu : u ≤ w) {o : Table.Map Ω}
    (B : Table.Map Ω → G →L[ℝ] G) (A : Table.Map Ω → G →L[ℝ] Table.Map Ω)
    (A' : Table.Map Ω → G →L[ℝ] Table.Map Ω)
    (h : ∀ᶠ x in 𝓝 o, A x = (Table.relax cost nonneg measurable v w).comp (A' x)) :
    Path.Move.Insertion (Measure.count : Measure ℕ) o (Table.relax cost nonneg measurable u w)
      B A 0 where
  row x i := (shell cost measurable (w-u) (sub_nonneg.mpr hu) i).comp (A x)
  periods _ _ := 0
  balance := by
    filter_upwards [h] with x hx
    let L := Table.relax cost nonneg measurable u w
    let F := fun i : ℕ => L.comp ((shell cost measurable (w-u) (sub_nonneg.mpr hu) i).comp (A x))
    have hb (i : ℕ) : ‖F i‖ ≤ Real.exp (-(w-v))^i * ‖A' x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
      change ‖L (shell cost measurable (w-u) (sub_nonneg.mpr hu) i (A x g))‖ ≤ _
      rw [hx]
      refine (shell_bound cost nonneg measurable hv.le hu i (A' x g)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((A' x).le_opNorm g) (by positivity)
    have hq : Real.exp (-(w-v)) < 1 :=
      (Real.exp_lt_exp.mpr (by linarith only [hv])).trans_eq Real.exp_zero
    have hs : Summable fun i => ‖F i‖ := .of_nonneg_of_le (fun _ => norm_nonneg _) hb
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_right _)
    have hi : Integrable F Measure.count := integrable_count_iff.mpr hs
    have hzero : (fun i : ℕ => paid ((shell cost measurable (w-u) (sub_nonneg.mpr hu) i).comp (A x))
        (B x) 0) = 0 := funext fun i => paid_zero _ _
    refine ⟨hi,?_,?_,?_⟩
    · rw [hzero]
      refine integrable_count_iff.mpr ?_
      refine (summable_zero (α := ℝ) (β := ℕ)).congr fun i => ?_
      exact (norm_zero (E := G →L[ℝ] Table.Map Ω)).symm
    · have h₁ : HasSum F (∫ i, F i ∂Measure.count) := by
        rw [integral_countable hi]
        have h₂ (i : ℕ) : (Measure.count : Measure ℕ).real {i} • F i = F i := by
          rw [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul]
        simp only [h₂]
        exact hs.of_norm.hasSum
      ext1 g
      let E : (G →L[ℝ] Table.Map Ω) →L[ℝ] Table.Map Ω := ContinuousLinearMap.apply ℝ _ g
      have h₂ := E.hasSum h₁
      have h₃ := shell_sum cost nonneg measurable hv hu (A' x g)
      have h₄ : (fun i => E (F i)) = fun i => L (shell cost measurable (w-u) (sub_nonneg.mpr hu) i
          (Table.relax cost nonneg measurable v w (A' x g))) := funext fun i => by
        change L (shell cost measurable (w-u) (sub_nonneg.mpr hu) i (A x g)) = _
        rw [hx]
        rfl
      change E (∫ i, F i ∂Measure.count) = A x g
      have h₅ : HasSum (fun i => E (F i)) (Table.relax cost nonneg measurable v w (A' x g)) := by
        rw [h₄]
        exact h₃
      exact (h₂.unique h₅).trans (congrArg (fun T : G →L[ℝ] Table.Map Ω => T g) hx).symm
    · rw [hzero]
      exact integral_zero _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
