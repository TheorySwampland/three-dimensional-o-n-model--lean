module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pack.Probe

/-! Reading a compact test at the origin in the odd box unit
gives exactly its second moment under the variance-normalized
field law. No comparison constant is lost in this identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack

open MeasureTheory Critical Filter Scaling StatisticalMechanics
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (State)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open NonGaussian (betaChi)
open Letter
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest}

abbrev boxUnit {ν : State} (hν : IsFreeBoundaryState betaChi ν) :=
  varianceUnit ν (NonGaussian.Mesh.input_of_free hν).positive.twoPoint_nonneg

theorem box_scale (hν : IsFreeBoundaryState betaChi ν) (l : ℕ) :
    (boxUnit hν (Bump.mesh l)).val = Bump.scale ν l := by
  apply mul_left_cancel₀ (pow_ne_zero 3 (Bump.mesh l).property.ne')
  have hr : meshRadius (Bump.mesh l) = width l := meshRadius_reciprocal _ (width_pos _)
  have h := Bump.volume_scale ν l 1
  rw [one_mul,mul_comm] at h
  rw [boxUnit,cell_volume_mul_unit,hr,h,Critical.amplitude,← NonGaussian.Threshold.boxSum_eq,
    Real.sqrt_mul (by positivity),Bump.unit,one_mul,mul_inv]

theorem origin (f : SpinTest 2) : Bump.translate 0 f = f := by
  apply SchwartzMap.ext
  intro x
  simp [Bump.translate,SchwartzMap.compSubConstCLM_apply]
  exact congrArg f (sub_zero x)

theorem second_field (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : Stair.Interior f) (l : ℕ) :
    (∫ σ, Stair.field ν 0 l f 0 0 σ ^ 2 ∂ν.toMeasure) =
      second (law ν S (boxUnit hν) (Bump.mesh l)) f := by
  simp_rw [Stair.field_raw ν hS hf,origin]
  rw [second,second_law ν hS,box_scale,probeNorm,mul_pow,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  simp_rw [mul_pow,integral_const_mul]
  rfl

variable {F : Filter ℕ} {L : ℕ → ℕ} {μ : FieldLaw 2} {t : ℝ}

theorem unit_variance (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : Stair.Interior f) (ht : 0 < t)
    (h : HasFieldLimit F (fun i => law ν S (boxUnit hν) (Bump.mesh (L i))) μ)
    (he : second μ f = 1) :
    ∀ᶠ i in F, UnitVariance ν (L i) f t := by
  have hh := (h.2 2 (fun _ => componentTest 0 f)).2.2
  have hm : Tendsto (fun i => second (law ν S (boxUnit hν) (Bump.mesh (L i))) f)
      F (𝓝 1) := by
    rw [← he]
    simpa only [mixedMoment,Fin.prod_const,second] using hh
  have hu := ((hm.sub_const 1).pow 2).eventually_le_const
    (show (1-1:ℝ)^2 < (t^2)^2/12 by rw [sub_self,zero_pow (by decide)]; positivity)
  filter_upwards [hu] with i hi
  rw [UnitVariance,second_field hν hS hf]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack
end
