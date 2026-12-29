module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Cluster

/-! Positive physical heat evolution separates the two hemispherical
insertions in the original Euclidean coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical Critical.Interaction MeasureTheory Filter Real
open NonGaussian (betaChi)
open Recovery.Plane (project mirror_preserving stationary)
open Recovery.Plane.Embedding (pull)
open Selection.Letter.Packet.Field.Annulus (move)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open QFTInfra.Foundation (Point)
open scoped Topology ComplexInnerProductSpace

variable {μ : FieldLaw 2} {c Δ : ℝ}

def split (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ)
    (T U : ℝ) (v : Point 2) (ω : Field 2) :=
  U * half hu (move v ω) + T * half hu (zeroMirror ω)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

include hν hS ha hl hn

theorem prepared_moved (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ)
    (hm : FirstZero.RegularLaw (μ.map fun ω => c • ω)) (hΔ : Δ ∈ Set.Ioo (0:ℝ) (3/2))
    (T U : ℝ) {v : Point 2} (hv : 0 ≤ v 0) :
    ⟪(prepared hu hm hΔ T).val,pull (stationary hν hS ha hl v) (prepared hu hm hΔ U).val⟫ =
      Complex.ofReal (∫ ω, exp (split hu T U v ω) ∂μ.toMeasure) := by
  have hz := mirror_preserving hν hS hl
  have hf := stationary hν hS ha hl v
  have he : ⇑(pull hz (wave hu hm hΔ T))
      =ᵐ[μ.toMeasure] fun ω => (exp (T * half hu (zeroMirror ω)) : ℂ) :=
    (Lp.coeFn_compMeasurePreserving _ hz).trans
      (hz.quasiMeasurePreserving.ae_eq_comp (wave_ae hu hm hΔ T))
  have hg : ⇑(pull hf (wave hu hm hΔ U))
      =ᵐ[μ.toMeasure] fun ω => (exp (U * half hu (move v ω)) : ℂ) :=
    (Lp.coeFn_compMeasurePreserving _ hf).trans
      (hf.quasiMeasurePreserving.ae_eq_comp (wave_ae hu hm hΔ U))
  rw [prepared,prepared,translated_inner hν hS ha hl hn
    (wave_future hu hm hΔ T) (wave_future hu hm hΔ U) hv,L2.inner_def,
    ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [he,hg] with ω hx hy
  rw [hx,hy,RCLike.inner_apply,Complex.conj_ofReal,split,exp_add,Complex.ofReal_mul]

theorem state_moved (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ)
    (hm : FirstZero.RegularLaw (μ.map fun ω => c • ω)) (hΔ : Δ ∈ Set.Ioo (0:ℝ) (3/2))
    (T U : ℝ) {v : Point 2} (hv : 0 ≤ v 0) :
    ⟪(state hu hm hΔ T).val,pull (stationary hν hS ha hl v) (state hu hm hΔ U).val⟫ =
      Complex.ofReal (exp (-(free hu T + free hu U)/2) *
        ∫ ω, exp (split hu T U v ω) ∂μ.toMeasure) := by
  rw [state,state,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,
    map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    prepared_moved hν hS ha hl hn hu hm hΔ T U hv,← mul_assoc,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← exp_add,neg_add,add_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
