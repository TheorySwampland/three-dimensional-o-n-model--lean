module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Definition

/-!
# Passing a compact uniform limit through the Ward integral
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.StressAction

open QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open scoped Topology

theorem setIntegral_limit {F : ℝ → Point 2 → ℝ} {f : Point 2 → ℝ} {L : Set (Point 2)}
    (hL : IsCompact L) (hF : ∀ᶠ t in 𝓝[>] (0 : ℝ), ContinuousOn (F t) L)
    (hu : TendstoUniformlyOn F f (𝓝[>] 0) L) :
    Tendsto (fun t => ∫ x in L, F t x) (𝓝[>] 0) (𝓝 (∫ x in L, f x)) := by
  have hf : IntegrableOn f L := (hu.continuousOn hF.frequently).integrableOn_compact hL
  have hi : IntegrableOn (fun _ : Point 2 => (1:ℝ)) L :=
    integrableOn_const hL.measure_lt_top.ne
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖ + 1)
    (hF.mono fun _ h => (h.integrableOn_compact hL).1) ?_ (hf.norm.add hi) ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos] with t ht
    filter_upwards [ae_restrict_mem hL.measurableSet] with x hx
    have hd := ht x hx
    rw [dist_comm, dist_eq_norm] at hd
    calc
      ‖F t x‖ ≤ ‖F t x - f x‖ + ‖f x‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + ‖f x‖ := add_le_add hd.le le_rfl
      _ = _ := add_comm _ _
  · filter_upwards [ae_restrict_mem hL.measurableSet] with x hx using hu.tendsto_at hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.StressAction
end
