module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Uniform

/-! The real period matrix is the identity at the physical table.
Remove the discount only after an integer displacement has been
specified. The bound on this operation is independent of the table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network Finset
open Chart.Phase (along geometric)
open scoped Topology Ring

variable {V G U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {θ : ℝ} {M : G →L[ℝ] G}

abbrev Corrections (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] :=
  Flow.Seq (G →L[ℝ] G) × Flow.Seq (G →L[ℝ] G)

def recover (θ : ℝ) (n : ℤ) : Corrections G →L[ℝ] (G →L[ℝ] G) :=
  (θ^n.natAbs)⁻¹ • chargeAt n

theorem recover_norm (h : 0 < θ) (n : ℤ) (q : Corrections G) :
    ‖recover θ n q‖ ≤ (θ^n.natAbs)⁻¹ * ‖q‖ := by
  rw [recover,_root_.smul_apply,norm_smul_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (chargeAt_bound n q) (by positivity)

theorem period_small (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hθ : θ ∈ Set.Ioo (0:ℝ) 1) : |θ| * ‖(1:G →L[ℝ] G)‖ < 1 := by
  rw [abs_of_pos hθ.1]
  exact (mul_le_of_le_one_right hθ.1.le ContinuousLinearMap.norm_id_le).trans_lt hθ.2

theorem recover_near (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (hθ : θ ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ M : G →L[ℝ] G in 𝓝 0, IsUnit (1+M) ∧
      ∀ n, recover θ n (charges θ (1+M)) = geometric (1+M) n := by
  have ht : Tendsto (fun M : G →L[ℝ] G => 1 + M) (𝓝 0) (𝓝 1) := by
    have h : Continuous (fun M : G →L[ℝ] G => 1 + M) := continuous_const.add continuous_id
    have hs := h.tendsto 0
    rw [add_zero] at hs
    exact hs
  filter_upwards [ht.eventually (charges_near (period_small G hθ))] with M h
  refine ⟨h.1,fun n => ?_⟩
  rw [recover,_root_.smul_apply,h.2,smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ hθ.1.ne'),one_smul]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
