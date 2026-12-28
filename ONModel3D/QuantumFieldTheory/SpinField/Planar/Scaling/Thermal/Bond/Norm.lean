module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Identity
import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Limit
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Ward

/-! The intrinsic normalization tends to zero by purity. After unit
normalization, the pairing of nested projections reads a ratio of
one-end norms without an independently chosen amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open scoped InnerProductSpace Topology

variable {ν : State} {r s : ℝ}

theorem integral_U (ν : State) (z : Site) : (∫ σ, Unit.U ν z σ ∂ν.toMeasure) = 0 := by
  have hi := (bondValue 2 (z,0)).continuous.integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  simp only [Unit.U, ContinuousMap.sub_apply, ContinuousMap.const_apply, readings,
    integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

private theorem compare (hν : IsFreeBoundaryState betaChi ν) (G : C(SpinConfiguration 2,ℝ))
    (hG : (∫ σ, G σ * wall ν r 0 σ ∂ν.toMeasure) =
      ∫ σ, Unit.U ν 0 σ * wall ν r 0 σ ∂ν.toMeasure) :
    D ν r ^ 2 ≤ ∫ σ, G σ ^ 2 ∂ν.toMeasure := by
  have hc := Infrared.integral_product_sq_le ν G.continuous (wall ν r 0).continuous
  have he : (∫ σ, Unit.U ν 0 σ * wall ν r 0 σ ∂ν.toMeasure) = D ν r ^ 2 := by
    rw [D_sq]
    simp only [wall_origin]
    exact Stiffness.Window.integral_mul_resample (NonGaussian.Threshold.state_of_free hν).gibbs _ _
  rw [hG, he, ← D_sq, sq (D ν r ^ 2)] at hc
  exact le_of_mul_le_mul_left hc (sq_pos_of_pos (D_pos hν r))

theorem D_le_one (hν : IsFreeBoundaryState betaChi ν) (r : ℝ) : D ν r ≤ 1 := by
  have hc := Unit.heatCov_le_one hν 0
  rw [Unit.heatCov_eq, Nat.cast_zero, Pi.single_zero] at hc
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  exact (compare hν (Unit.U ν 0) rfl).trans (by simpa only [sq] using hc)

theorem D_sq_le_resample (hν : IsFreeBoundaryState betaChi ν) {A : Finset Site}
    (ha : A ⊆ ball r) :
    D ν r ^ 2 ≤ ∫ σ, resample betaChi A (Unit.U ν 0) σ ^ 2 ∂ν.toMeasure := by
  refine compare hν ⟨_, continuous_resample _ _ _⟩ ?_
  symm
  exact exterior_pair hν A _ _ (by
    simp only [wall_origin]
    exact wall_fill_of_subset ha _)

theorem tendsto_D (hν : IsFreeBoundaryState betaChi ν) : Tendsto (D ν) atTop (𝓝 0) := by
  obtain ⟨F,hF⟩ := Stiffness.Decouple.exists_observe (edge_depends ν 0)
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp (eventually_subset_box (edge 0))
  have hs := NonGaussian.Threshold.state_of_free hν
  have ht := Stiffness.Window.tendsto_sq_resample_sub hs.pure hs.gibbs
    (fun n => hr₀ (n+r₀) (Nat.le_add_left _ _)) F
  simp only [hF, integral_U, sub_zero] at ht
  refine tendsto_order.mpr ⟨fun _ hx => .of_forall fun r => hx.trans (D_pos hν r), ?_⟩
  intro ε hε
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const (sq_pos_of_pos hε)).exists
  filter_upwards [eventually_gt_atTop (2 * (↑(n+r₀ : ℕ) : ℝ))] with r hr
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((D_sq_le_resample hν (box_subset_ball hr)).trans_lt hn)

def direction (ν : State) (r : ℝ) (z : Site) : Vector ν := (D ν r)⁻¹ • P ν r z

theorem norm_direction (hν : IsFreeBoundaryState betaChi ν) (r : ℝ) (z : Site) :
    ‖direction ν r z‖ = 1 := by
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (D_pos hν r)),
    norm_P hν, inv_mul_cancel₀ (D_pos hν r).ne']

theorem direction_nested (hν : IsFreeBoundaryState betaChi ν) (hrs : r ≤ s) :
    ⟪direction ν r 0, direction ν s 0⟫_ℝ = D ν s / D ν r := by
  rw [direction, direction, real_inner_smul_left, real_inner_smul_right, inner_nested hν hrs,
    sq, ← mul_assoc (D ν s)⁻¹, inv_mul_cancel₀ (D_pos hν s).ne', one_mul, inv_mul_eq_div]

theorem direction_pair (hν : IsFreeBoundaryState betaChi ν) (hr : 1 < r)
    {n : ℕ} (hn : 2*r + 3 < (n : ℝ)) :
    ⟪direction ν r 0, direction ν r (endSite n)⟫_ℝ = (Unit.p ν n / D ν r)^2 := by
  rw [direction, direction, real_inner_smul_left, real_inner_smul_right,
    ← heatCov_eq_inner hν hr hn, div_pow, Unit.p_sq hν]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
