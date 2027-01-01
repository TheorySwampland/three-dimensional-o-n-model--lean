module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Iterate

/-! Transition to an open neighborhood after choosing the loss in
the inverse exponent. Only the center uses a physical energy law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Change

open Filter Real
open scoped Classical Topology Ring

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {C d : ℝ}
    {D S : F ≃ₗ[ℝ] F} {P : F ≃ₗ[ℝ] G}
    {ι : Type} {l : Filter ι} {M : ι → F →L[ℝ] F}

variable [FiniteDimensional ℝ F]

theorem Chart.neighborhood (h : Chart P C) (hs : Rate P D 0) (hd : 0 < d)
    (ht : Tendsto M l (𝓝 (linear D))) :
    ∀ᶠ i in l, IsUnit (M i) ∧ Rate P (action (M i)) d ∧
      ∀ z, ‖action (M i) z‖ ≤ (‖linear D‖+1)*‖z‖ := by
  obtain ⟨hu,hv⟩ := inverse_limit ht
  have hh : Tendsto (fun i => C*‖(M i)⁻¹ʳ - linear D.symm‖*C+1) l (𝓝 1) := by
    simpa only [sub_self,norm_zero,mul_zero,zero_mul,zero_add] using
      ((((hv.sub_const (linear D.symm)).norm.const_mul C).mul_const C).add_const (1:ℝ))
  filter_upwards [hu,hh.eventually (gt_mem_nhds (Real.one_lt_exp_iff.mpr hd)),
    ht.norm.eventually (gt_mem_nhds (lt_add_one ‖linear D‖))] with i hi he hm
  refine ⟨hi,h.perturb hs hi (le_of_lt he),fun z => ?_⟩
  rw [action_eq hi]
  exact (M i).le_of_opNorm_le (le_of_lt hm) z

omit [FiniteDimensional ℝ F] in
theorem Chart.bounded (h : Chart P C) (hs : Rate P D 0) (n : ℕ) (z : F) :
    ‖(D⁻¹^n) z‖ ≤ C^2 * ‖z‖ := by
  simpa only [zero_mul,Real.exp_zero,mul_one] using h.iterate hs n z

theorem forward (D : F ≃ₗ[ℝ] F) (z : F) :
    ‖D z‖ ≤ (‖linear D‖+1)*‖z‖ :=
  (linear D).le_of_opNorm_le (le_add_of_nonneg_right zero_le_one) z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Change
end
