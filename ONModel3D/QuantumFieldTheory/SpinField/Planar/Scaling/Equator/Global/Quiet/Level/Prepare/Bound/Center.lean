module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Bound.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word
import Mathlib.Tactic.Linarith

/-! The charge of a single field is nonzero. Its mean therefore
vanishes, first for compact windows and then for every density. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Set Real
open QFTInfra.Foundation (Point)
open Recovery.Plane (future)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {c Δ A : ℝ} {F : Point 2 → ℝ} {f : RealTest}

theorem window_integral_zero (h : FirstZero.RegularLaw Q) (hf : Collision.Window f) :
    (∫ w, w (componentTest 0 f) ∂Q.toMeasure) = 0 := by
  have hi : Integrable (fun w => magnetic w f) Q.toMeasure := by
    simpa using Collision.integrable_word h.products [f] []
  have he : (∫ w, magnetic w f ∂Q.toMeasure) = 0 := by
    simpa [FirstZero.table,Collision.moment] using
      h.stable.symmetric.neutral [⟨f,hf⟩] [] (by simp)
  have hr : (∫ w, (magnetic w f).re ∂Q.toMeasure) = 0 :=
    (integral_re hi).trans (congrArg Complex.re he)
  simpa [magnetic] using hr

theorem value_integral_zero (h : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hf : Collision.Window f) : (∫ w, value c f w ∂Q.toMeasure) = 0 := by
  have he := window_integral_zero h hf
  rw [ProbabilityMeasure.toMeasure_map] at he
  erw [integral_map (Sphere.scale_law Q c).measurable.aemeasurable
    (continuous_eval_const (componentTest 0 f)).aestronglyMeasurable] at he
  exact he

variable {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ} {X : Lp ℝ 2 Q.toMeasure}

theorem DensityReads.integral_zero (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hX : DensityReads hu F X) : (∫ w, X w ∂Q.toMeasure) = 0 := by
  obtain ⟨A,f,hf,hX⟩ := hX
  have hc : MemLp (fun _ => (1:ℝ)) 2 Q.toMeasure := memLp_const 1
  let v := hc.toLp _
  have hi (Y : Lp ℝ 2 Q.toMeasure) : ⟪v,Y⟫_ℝ = ∫ w, Y w ∂Q.toMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hc.coeFn_toLp] with w hw
    change ⟪hc.toLp _ w,Y w⟫_ℝ = _
    rw [hw,Real.inner_apply,one_mul]
  rw [← hi]
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := v)).inner (𝕜 := ℝ) hX)
    (tendsto_const_nhds.congr fun n => ?_)
  rw [hi]
  exact ((integral_congr_ae (reading_ae hu _)).trans (value_integral_zero hr (hf.window n))).symm

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {b : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing b) (hl : Tendsto (fun n => law ν S z (b n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))

include hν hS ha hl hn in
theorem DensityReads.one_le (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (h : Upper (3-Δ) A F)
    (hX : DensityReads hu (future.indicator F) X)
    (hx : MemLp (fun w => exp (X w)) 2 Q.toMeasure) : 1 ≤ ‖expVector hx‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [one_pow]
  exact one_le_project hν hS ha hl hn hx
    (hX.measurable_future ⟨hΔ.1,by linarith only [hΔ.2]⟩ h)
    ((Lp.memLp X).integrable (by simp)) (hX.integral_zero hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
