module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Sign.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Cluster

/-! Spin reversal exchanges the two hemispherical waves. Their norms coincide, so the normalizing factor is unchanged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Sphere (test half half_ae wave wave_ae state prepared source norm_prepared)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ : ℝ}
    (h : Keeps Q antipode) (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hm : FirstZero.RegularLaw (Q.map fun w => c • w)) (hΔ : Δ ∈ Set.Ioo (0:ℝ) (3/2))

include h hΔ in
theorem half_map : (half hu) ∘ antipode =ᵐ[Q.toMeasure] fun w => -half hu w := by
  obtain ⟨j,-,hj⟩ := half_ae hu hΔ
  filter_upwards [hj,h.preserving.quasiMeasurePreserving.ae hj] with w h₁ h₂
  refine tendsto_nhds_unique h₂ (h₁.neg.congr fun n => ?_)
  change -(c * w (componentTest 0 (test (3-Δ) (j n)))) =
    c * -w (componentTest 0 (test (3-Δ) (j n)))
  rw [mul_neg]

theorem wave_map (T : ℝ) : h.lift (wave hu hm hΔ T) = wave hu hm hΔ (-T) := by
  apply Lp.ext
  filter_upwards [h.lift_ae (wave hu hm hΔ T),
    h.preserving.quasiMeasurePreserving.ae_eq_comp (wave_ae hu hm hΔ T),wave_ae hu hm hΔ (-T),
    half_map h hu hΔ] with w h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,Function.comp_apply]
  rw [Function.comp_apply] at h₄
  rw [h₄,neg_mul,mul_neg]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p)

include hν hS hp hQ

theorem state_map (T : ℝ) : h.act (state hu hm hΔ T) = state hu hm hΔ (-T) := by
  have hn := law_ne_zero_of_second (cluster_unit hν hS hp hQ).2
  obtain ⟨a,ha,hl⟩ := hQ
  have he : h.act (prepared hu hm hΔ T) = prepared hu hm hΔ (-T) := by
    rw [prepared,prepared,h.act_project,wave_map]
  have hx := congrArg norm he
  rw [LinearIsometry.norm_map,norm_prepared hu hm hΔ hν hS ha hl hn,
    norm_prepared hu hm hΔ hν hS ha hl hn] at hx
  rw [state,state,map_smul,he,neg_div,neg_div,Real.exp_injective hx]

theorem source_map (hs : Scales Q Δ) (T : ℝ) :
    h.act (source hν hS hp hQ hs T) = source hν hS hp hQ hs (-T) :=
  state_map h (Sphere.calibrate hν hS hp hQ hs).2.1 (Sphere.calibrate hν hS hp hQ hs).2.2
    (Sphere.calibrate hν hS hp hQ hs).1 hν hS hp hQ T

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign
