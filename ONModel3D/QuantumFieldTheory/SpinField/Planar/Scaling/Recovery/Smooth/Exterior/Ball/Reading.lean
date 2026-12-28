module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import MaximalCorrelation.Bound

/-!
# Maximal correlation on two bounded magnetic regions

Only reflection positivity of the original free state is used in the
lattice estimate. The passage to the limit requires weak convergence
in the chosen magnetic unit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball

open Critical Scaling NonGaussian MeasureTheory ProbabilityTheory Filter QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 maximal_correlation_bound_explicit)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticePoint translationSite norm_latticePoint_translationSite_sub_le)
open scoped Topology BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {R : ℝ} {a : Spacing} {v : Point 2}

private theorem lattice_local (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hS : IsRawField S) (z : Spacing → Spacing) (ha : a.val ≤ 1)
    {d : Site} (hd : ‖latticePoint a.val d - v‖ ≤ a.val)
    {X : Field 2 →ᵇ ℝ} (hX : Measurable[information (Metric.closedBall v R)] X) :
    IsLocalL2 ν.toMeasure (Metric.closedBall d (readingRadius a R))
      (fun σ => X ((z a).val • S a σ)) := by
  have hm := X.continuous.measurable.comp (lattice_scaled hS z a).1
  refine ⟨hm,MemLp.of_bound hm.aestronglyMeasurable ‖X‖
    (.of_forall fun _ => X.norm_coe_le_norm _), (local_lattice hS z a hX).mono ?_⟩
  intro x hx
  exact site_near_center ha hd (by
    rw [← dist_eq_norm]
    exact Metric.mem_closedBall.mp hx)

theorem mesh_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (ha : a.val ≤ 1) (hr : 0 ≤ R)
    (hv : 8 * (R + 3) ≤ ‖v‖) (X Y : Field 2 →ᵇ ℝ)
    (hX : Measurable[information (Metric.closedBall 0 R)] X)
    (hY : Measurable[information (Metric.closedBall v R)] Y) :
    Cross (law ν S z a).toMeasure X Y (600 * (R + 3) / ‖v‖) := by
  have hz : latticePoint a.val 0 = 0 := by ext; simp [latticePoint]
  have h₀ : ‖latticePoint a.val 0 - (0 : Point 2)‖ ≤ a.val := by
    simpa only [hz,sub_zero,norm_zero] using a.property.le
  have hd := norm_latticePoint_translationSite_sub_le a.property v
  have hx := lattice_local ν hS z ha h₀ hX
  have hy := lattice_local ν hS z ha hd hY
  obtain ⟨hsep,hc⟩ := reading_separation ha hr hd hv
  have hb := maximal_correlation_bound_explicit (Spin 2) ν.toMeasure
    (Threshold.reflected hν).1 0 (translationSite a.val v) (readingRadius a R)
    (readingRadius a R) (by rw [max_self]; exact hsep) _ _ hx hy
  rw [Real.sqrt_mul_self (by positivity)] at hb
  rw [law,ProbabilityMeasure.toMeasure_map,Cross.map_iff (lattice_scaled hS z a).1
    X.continuous.measurable Y.continuous.measurable]
  exact (Cross.of_variance hx.memLp hy.memLp (by positivity) hb).mono hc

theorem separated {ι : Type*} {l : Filter ι} [l.NeBot] {b : ι → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hb : Tendsto b l atBot) (h : Tendsto (fun i => law ν S z (b i)) l (𝓝 μ))
    (hr : 0 ≤ R) (hv : 8 * (R + 3) ≤ ‖v‖) :
    Separated μ (Metric.closedBall 0 R) (Metric.closedBall v R) (600 * (R + 3) / ‖v‖) := by
  apply Separated.of_continuous
  intro X Y hX hY
  have he := (tendsto_spacing_zero.comp hb).eventually_le_const (by norm_num : (0:ℝ) < 1)
  have hu := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
  have hi (F : Field 2 →ᵇ ℝ) (P : FieldLaw 2) : MemLp F 2 P.toMeasure :=
    MemLp.of_bound F.continuous.measurable.aestronglyMeasurable ‖F‖
      (.of_forall F.norm_coe_le_norm)
  apply Cross.limit (he.mono fun i hi => mesh_pair hν hS z (a := b i) hi hr hv X Y hX hY)
  · simp only [covariance_eq_sub (hi X _) (hi Y _)]
    exact (hu (X * Y)).sub ((hu X).mul (hu Y))
  · simp only [sq]
    exact hu (X * X)
  simp only [sq]
  exact hu (Y * Y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball
end
