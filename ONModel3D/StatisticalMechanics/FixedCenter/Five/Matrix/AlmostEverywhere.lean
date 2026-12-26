module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Experiment
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Tactic

/-! The logarithmic Jacobian bound holds almost everywhere on the full
stacked space, without an assumption about the derivatives of the samples. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix Set MeasureTheory
open scoped NNReal

variable {κ ι : Type*} [Fintype κ] [Fintype ι]
variable {u : (ι → ℝ) → ι → ℝ} {B : ℝ≥0}

theorem differentiableAt_replica {x : κ × ι → ℝ} (hd : DifferentiableAt ℝ (stack κ u) x)
    (b : κ) : DifferentiableAt ℝ u (replica x b) := by
  let f := fun y : ι → ℝ => x + fun p : κ × ι => y p.2 - x (b, p.2)
  let g := fun z : κ × ι → ℝ => replica z b
  have hf : Differentiable ℝ f := by unfold f; fun_prop
  have hg : Differentiable ℝ g := by unfold g replica; fun_prop
  have he : f (replica x b) = x := by ext p; simp [f, replica]
  have hu : (g ∘ stack κ u ∘ f) = u := by
    ext y i
    have hy : replica (f y) b = y := by ext j; simp [f, replica]
    change u (replica (f y) b) i = u y i
    rw [hy]
  rw [← hu]
  exact (hg _).comp _ ((show DifferentiableAt ℝ (stack κ u) (f (replica x b)) by
    rwa [he]).comp _ (hf _))

theorem ae_differentiableAt_replica (hu : LipschitzWith B u) :
    ∀ᵐ x : κ × ι → ℝ, ∀ b, DifferentiableAt ℝ u (replica x b) := by
  filter_upwards [(lipschitzWith_stack (κ := κ) hu).ae_differentiableAt] with x hx
  exact differentiableAt_replica hx

variable [DecidableEq κ] [DecidableEq ι] {s r D q : ℝ} {L : Matrix κ κ ℝ}

theorem Dissipative.ae_log_det_experiment (hL : Dissipative L q) (h : FieldBound u s D)
    (hC : 3 + D ≤ q) (hs : s ∈ Ioo (0 : ℝ) 1) (hr : Step s r) (hu : LipschitzWith B u) :
    ∀ᵐ x : κ × ι → ℝ,
      let J := orientation s • block (fun b => jacobian u (replica x b))
      DifferentiableAt ℝ (experiment L s u r) x ∧
      0 < (fderiv ℝ (experiment L s u r) x).det ∧
      |Real.log (fderiv ℝ (experiment L s u r) x).det - r * trace (Linear.broadcast ι L * J)| ≤
        r ^ 2 * ∑ b, hsSq (jacobian u (replica x b)) := by
  filter_upwards [ae_differentiableAt_replica (κ := κ) hu,
    (lipschitzWith_experiment L s r hu).ae_differentiableAt] with x hx hd
  exact ⟨hd, hL.log_det_experiment h hC hs hr hx⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
