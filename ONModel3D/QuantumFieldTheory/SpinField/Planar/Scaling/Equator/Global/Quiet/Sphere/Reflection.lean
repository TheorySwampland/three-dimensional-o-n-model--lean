module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Wave

/-! The two hemispheres are paired by the genuine magnetic reflection
form. Different upper and lower source strengths give the mixed partition
function before normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical Filter MeasureTheory Real
open NonGaussian (betaChi)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Recovery.Plane (space vacuum project vacuum_ae reflected_complex mirror_preserving)
open scoped Topology ComplexInnerProductSpace

variable {μ : FieldLaw 2} {c Δ : ℝ}

def mixed (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ) (T U : ℝ)
    (ω : Field 2) : ℝ :=
  U * half hu ω + T * half hu (zeroMirror ω)

def prepared (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ)
    (hm : FirstZero.RegularLaw (μ.map fun ω => c • ω)) (hΔ : Δ ∈ Set.Ioo (0:ℝ) (3/2))
    (T : ℝ) : space μ := project μ (wave hu hm hΔ T)

variable (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ)
    (hm : FirstZero.RegularLaw (μ.map fun ω => c • ω)) (hΔ : Δ ∈ Set.Ioo (0:ℝ) (3/2))

include hm hΔ in
theorem mixed_integrable (hz : MeasurePreserving zeroMirror μ.toMeasure μ.toMeasure)
    (T U : ℝ) : Integrable (fun ω => exp (mixed hu T U ω)) μ.toMeasure := by
  simp only [mixed,exp_add]
  exact (half_laplace hu hm hΔ U).integrable_mul
    ((half_laplace hu hm hΔ T).comp_measurePreserving hz)

theorem prepared_zero : prepared hu hm hΔ 0 = Recovery.Plane.vacuum μ := by
  have he : wave hu hm hΔ 0 = (Recovery.Plane.vacuum μ).val := by
    apply Lp.ext
    filter_upwards [wave_ae hu hm hΔ 0, vacuum_ae μ] with ω ha hb
    rw [ha,hb,zero_mul,exp_zero,Complex.ofReal_one]
  rw [prepared,he]
  exact Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (Recovery.Plane.vacuum μ).property)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing}

theorem prepared_inner (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (T U : ℝ) :
    ⟪prepared hu hm hΔ T,prepared hu hm hΔ U⟫ =
      Complex.ofReal (∫ ω, exp (mixed hu T U ω) ∂μ.toMeasure) := by
  have hz := mirror_preserving hν hS hl
  have he : ⇑(Lp.compMeasurePreservingₗᵢ ℂ zeroMirror hz (wave hu hm hΔ T))
      =ᵐ[μ.toMeasure] fun ω => (exp (T * half hu (zeroMirror ω)) : ℂ) :=
    (Lp.coeFn_compMeasurePreserving _ hz).trans
      (hz.quasiMeasurePreserving.ae_eq_comp (wave_ae hu hm hΔ T))
  rw [prepared,prepared,← reflected_complex hν hS ha hl hn
    (wave_future hu hm hΔ T) (wave_future hu hm hΔ U),L2.inner_def,
    ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [he,wave_ae hu hm hΔ U] with ω hx hy
  rw [hx,hy,RCLike.inner_apply,Complex.conj_ofReal,mixed,exp_add,Complex.ofReal_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
