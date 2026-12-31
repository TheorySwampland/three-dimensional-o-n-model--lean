module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-! On compact windows the even Taylor polynomials are dominated by the two square-integrable hyperbolic cosines. Pass the uniform estimate to their actual integrals. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even

open Critical Filter MeasureTheory NonGaussian
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {c Δ B : ℝ} {X Y : Lp ℝ 2 Q.toMeasure}

private theorem partial_continuous (N : ℕ) : Continuous (partialSum N) :=
  continuous_finsetSum _ fun _ _ => (continuous_id.pow _).div_const _

private theorem mean_limit (hx : MemLp (fun w => Real.cosh (X w)) 2 Q.toMeasure) :
    Tendsto (fun n => ∫ w, partialSum n (X w) ∂Q.toMeasure)
      atTop (𝓝 (∫ w, Real.cosh (X w) ∂Q.toMeasure)) := by
  refine tendsto_integral_of_dominated_convergence (fun w => Real.cosh (X w))
    (fun n => (partial_continuous n).comp_aestronglyMeasurable (Lp.aestronglyMeasurable X))
    (hx.integrable one_le_two) (fun n => .of_forall fun w => ?_)
    (.of_forall fun w => partial_tendsto _)
  exact (Real.norm_of_nonneg (partial_bounds n _).1).trans_le (partial_bounds n _).2

private theorem pair_limit (hx : MemLp (fun w => Real.cosh (X w)) 2 Q.toMeasure)
    (hy : MemLp (fun w => Real.cosh (Y w)) 2 Q.toMeasure) :
    Tendsto (fun n => ∫ w, partialSum n (X w) * partialSum n (Y w) ∂Q.toMeasure)
      atTop (𝓝 (∫ w, Real.cosh (X w) * Real.cosh (Y w) ∂Q.toMeasure)) := by
  refine tendsto_integral_of_dominated_convergence (fun w => Real.cosh (X w) * Real.cosh (Y w))
    (fun n => ((partial_continuous n).comp_aestronglyMeasurable (Lp.aestronglyMeasurable X)).mul
      ((partial_continuous n).comp_aestronglyMeasurable (Lp.aestronglyMeasurable Y)))
    (hx.integrable_mul hy) (fun n => .of_forall fun w => ?_)
    (.of_forall fun w => (partial_tendsto _).mul (partial_tendsto _))
  obtain ⟨hx',hx''⟩ := partial_bounds n (X w)
  obtain ⟨hy',hy''⟩ := partial_bounds n (Y w)
  exact (Real.norm_of_nonneg (mul_nonneg hx' hy')).trans_le
    (mul_le_mul hx'' hy'' hy' (hx'.trans hx''))

private theorem rescale {u : Field 2 → ℝ}
    (hi : Integrable u (Q.map fun w => c • w).toMeasure) :
    (∫ w, u w ∂(Q.map fun w => c • w).toMeasure) = ∫ w, u (c • w) ∂Q.toMeasure := by
  rw [ProbabilityMeasure.toMeasure_map] at hi ⊢
  exact integral_map (Sphere.scale_law Q c).measurable.aemeasurable hi.aestronglyMeasurable

theorem window {ν : Collision.State} {S : LatticeFamily} {p f g : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hB : 0 < B)
    (hf : Collision.Window f) (hg : Collision.Window g)
    (hX : ‖reading hu f‖ ≤ B) (hY : ‖reading hu g‖ ≤ B) :
    covariance (reading hu f) (reading hu g) ≤
      Real.exp (4*(1+2*B^2))^2 * (2*⟪reading hu f,reading hu g⟫_ℝ)^2 := by
  have hx := cosh_mem hB (tame_reading hu hr hB hf hX)
  have hy := cosh_mem hB (tame_reading hu hr hB hg hY)
  have hm := bounds hu hr hν hS hp hQ hf hg hX hY
  refine le_of_tendsto ((pair_limit hx hy).sub ((mean_limit hx).mul (mean_limit hy))) ?_
  filter_upwards with N
  have hs := series hr f g hm N
  rw [rescale (integrable_product hr f g N),rescale (integrable_partial hr f N),
    rescale (integrable_partial hr g N)] at hs
  have ha (t : RealTest) :
      (∫ w, partialSum N (reading hu t w) ∂Q.toMeasure) =
        ∫ w, partialSum N (component t (c • w)) ∂Q.toMeasure :=
    integral_congr_ae ((reading_ae hu t).fun_comp (partialSum N))
  have hb : (∫ w, partialSum N (reading hu f w) * partialSum N (reading hu g w) ∂Q.toMeasure) =
      ∫ w, partialSum N (component f (c • w)) * partialSum N (component g (c • w)) ∂Q.toMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [reading_ae hu f,reading_ae hu g] with w h h'
    rw [h,h']
    rfl
  rw [hb,ha,ha,sub_le_iff_le_add']
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even
