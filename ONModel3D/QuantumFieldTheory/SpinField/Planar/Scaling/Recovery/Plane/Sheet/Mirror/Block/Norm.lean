module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block.Mask

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Block

open Filter MeasureTheory Set
open StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (level lower upper mirror reindex)
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge
open Scaling.Equator.Loop.Time
open scoped ComplexConjugate ComplexInnerProductSpace

open Time (Bounded readLp readLp_ae project bounded_memLp)
open Light.Plane (Whole)

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit}

variable {x y : Row s} (B : Gate x y)

/-- In the reflected time pairing the two half-weights combine to the
full change of Gibbs weight. The prescribed input event is transported
by the same finite family of rotations. -/
theorem reflected_push (V : Reading) (σ : Config) :
    (push B V).val σ * conj ((push B V).val (reflection 0 0 σ)) =
      (pair B.factor σ : ℂ) * ((mask y V).val (B.change σ) *
        conj ((mask y V).val (reflection 0 0 (B.change σ)))) := by
  change value B σ * V.val (B.change σ) *
    conj (value B (reflection 0 0 σ) * V.val (B.change (reflection 0 0 σ))) =
      _ * ((hit y).indicator V.val (B.change σ) *
        conj ((hit y).indicator V.val (reflection 0 0 (B.change σ))))
  by_cases h : σ ∈ hit x
  · rw [value,value,indicator_of_mem h,indicator_of_mem ((mirror_hit _ _).mpr h),
      indicator_of_mem ((B.hit_change σ).mpr h),
      indicator_of_mem ((mirror_hit _ _).mpr ((B.hit_change σ).mpr h)),
      reflect_twice,B.reflect_change,map_mul,Complex.conj_ofReal]
    rw [pair,Complex.ofReal_mul]
    exact mul_mul_mul_comm _ _ _ _
  rw [value,indicator_of_notMem h,zero_mul,zero_mul,
    indicator_of_notMem (mt (B.hit_change σ).mp h),zero_mul,mul_zero]

theorem norm_push_eq (hν : IsFreeBoundaryState betaChi ν) (V : Reading) :
    ‖compress ν (push B V)‖ = ‖compress ν (mask y V)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [compress_norm hν,compress_norm hν]
  have hm : Measurable (mask y V).val :=
    (measurable_read _).mono (observed_le 2 _) le_rfl
  have ht := B.tilt hν (hm.mul (Complex.continuous_conj.measurable.comp
    (hm.comp (reflection_preserving hν 0 0).measurable)))
  exact congrArg Complex.re ((integral_congr_ae (.of_forall (reflected_push B V))).trans ht)

theorem norm_push (hν : IsFreeBoundaryState betaChi ν) (V : Reading) :
    ‖compress ν (push B V)‖ ≤ ‖compress ν V‖ :=
  (norm_push_eq B hν V).le.trans (norm_mask ν y V)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Block
end
