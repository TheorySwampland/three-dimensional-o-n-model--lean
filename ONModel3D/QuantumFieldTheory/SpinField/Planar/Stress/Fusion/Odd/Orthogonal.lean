module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Radial

/-!
# Even words are orthogonal to the first magnetic energy

Subtract a fixed dilation of the same word before taking the
normalized radial limit. This cancels the constant term without
making a choice of vacuum vector.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Critical Scaling NonGaussian Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

open Layer (eventually_unit)

variable {G : ScalarStressKernel 2 (Fin 2)} {s r : ℝ}

theorem tendsto_scale {r : ℝ} (hr : 0 < r) :
    Tendsto (fun s : ℝ => s*r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [zero_mul] using
      (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).mul_const r
  · filter_upwards [eventually_unit] with s hs using mul_pos hs.1 hr

theorem inner_move (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hs : UnitRadius s) (hr : UnitRadius r) (v w : Space G Δ) :
    ⟪flow G Δ r v,Layer.normalized G Δ s w⟫_ℝ =
      r^Δ * ⟪v,Layer.normalized G Δ (s*r) w⟫_ℝ := by
  simp only [Layer.normalized,smul_apply,real_inner_smul_right, flow_inner hc hb hr hs,
    Real.mul_rpow hs.1.le hr.1.le, mul_inv, mul_comm r s]
  have hp := Real.rpow_pos_of_pos hr.1 Δ
  field_simp

theorem stationary_difference (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {w : Space G Δ} (hw : StationaryTerm Δ (fun s => ⟪w,flow G Δ s w⟫_ℝ))
    (hr : UnitRadius r) :
    Tendsto (fun s => Layer.normalized G Δ s (w - flow G Δ r w)) (𝓝[>] 0) (𝓝 0) := by
  let y := w - flow G Δ r w
  have hy : Tendsto (fun s => ⟪w,Layer.normalized G Δ s y⟫_ℝ) (𝓝[>] 0) (𝓝 0) := by
    refine (hw.scale hr.1).congr' ?_
    filter_upwards [eventually_unit] with s hs
    rw [Layer.normalized,smul_apply,real_inner_smul_right,Real.rpow_neg hs.1.le]
    dsimp only [y]
    rw [map_sub,inner_sub_right,flow_mul hc hb hs hr]
  have hh := hy.sub ((hy.comp (tendsto_scale hr.1)).const_mul (r^Δ))
  rw [mul_zero,sub_zero] at hh
  have hi : Tendsto (fun s => ⟪y,Layer.normalized G Δ s y⟫_ℝ) (𝓝[>] 0) (𝓝 0) := by
    refine hh.congr' ?_
    filter_upwards [eventually_unit] with s hs
    conv => rhs; lhs; unfold y
    rw [inner_sub_left,inner_move hc hb hs hr]
    rfl
  exact Layer.strong_zero hc hb hi

theorem orthogonal_of_stationary (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {v w : Space G Δ} (hv : Eigen G Δ Δ v) (hΔ : 0 < Δ)
    (hw : StationaryTerm Δ (fun s => ⟪w,flow G Δ s w⟫_ℝ)) : ⟪v,w⟫_ℝ = 0 := by
  let r : ℝ := 1/2
  have hr : UnitRadius r := ⟨by norm_num [r],by norm_num [r]⟩
  let y := w - flow G Δ r w
  have hz := stationary_difference hc hb hw hr
  have hi := (tendsto_const_nhds (x := y)).inner (𝕜 := ℝ) hz
  rw [inner_zero_right] at hi
  have he := Layer.annihilate hc hb hv hi
  have hp := Real.rpow_lt_one hr.1.le (by norm_num [r] : r < 1) hΔ
  dsimp only [y] at he
  rw [inner_sub_right,← flow_symm hc hb hr,hv r hr,real_inner_smul_left,
    ← one_sub_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_pos.mpr hp).ne'

theorem even_stationary (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (a : Word) (ha : Even a.length) :
    StationaryTerm Δ (fun s => ⟪vector (magneticExtension K) Δ a,
      flow (magneticExtension K) Δ s (vector (magneticExtension K) Δ a)⟫_ℝ) := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  have hΔ : 0 < Δ := by linarith only [h.lower]
  obtain ⟨_,_,hw⟩ := Charge.exists_channel hν hS h
  have he := even_kernel hw h.primary hΔ a.label a.label ha a.distinct (Layer.centered_outer a)
  refine (he.const_mul (a.scale Δ)⁻¹).congr ?_
  filter_upwards [eventually_unit] with s hs
  have hi := Layer.normalized_read hc hb a a hs
  rw [Layer.normalized,smul_apply,real_inner_smul_right, sub_mul, one_mul,
    Real.rpow_sub hs.1,div_eq_mul_inv] at hi
  have hp := Real.rpow_pos_of_pos hs.1 Δ
  apply mul_left_cancel₀ (inv_ne_zero hp.ne')
  rw [hi]
  ring

theorem even_orthogonal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {v : Space (magneticExtension K) Δ} (hv : Eigen (magneticExtension K) Δ Δ v)
    (a : Word) (ha : Even a.length) : ⟪v,vector (magneticExtension K) Δ a⟫_ℝ = 0 := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  exact orthogonal_of_stationary hc hb hv (by linarith only [h.lower]) (even_stationary hν hS h a ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
