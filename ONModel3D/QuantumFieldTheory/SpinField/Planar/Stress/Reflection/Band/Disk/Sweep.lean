module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.System
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Angle

/-!
# Conditional integration at a selected site

A radial weakening parameter remains in the outer interval. The
parameter and a fresh independent spin can be integrated in either
order before averaging the other sites.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open StatisticalMechanics MeasureTheory Function

variable {Ω : Finset Site}

theorem continuous_sweep (x : Node Ω) (F : (Node Ω → ℝ) → ℝ) (hF : Continuous F) :
    Continuous (fun u : Node Ω → ℝ => u x * ∫ t in (0:ℝ)..u x, F (update u x t)) := by
  let g (u : Node Ω → ℝ) (p : unitInterval) := F (update u x (p.val * u x))
  have hc : Continuous (uncurry g) :=
    hF.comp (continuous_fst.update x ((continuous_subtypeVal.comp continuous_snd).mul
      ((continuous_apply x).comp continuous_fst)))
  have hi := continuous_parametric_integral_of_continuous (μ := volume) hc isCompact_univ
  simp only [Measure.restrict_univ] at hi
  refine (((continuous_apply x).pow 2).mul hi).congr fun u => ?_
  have he := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := 1)
    (f := fun t => F (update u x t)) (u x)
  rw [zero_mul, one_mul] at he
  dsimp only [g, Pi.mul_apply,Pi.pow_apply]
  rw [← he, sq, mul_assoc, Disk.unit_integral (fun p => F (update u x (p * u x)))]

namespace Sweep

theorem resample (x : ↥Ω) (f : Pattern 2 Ω → ℝ) (h : Continuous f) :
    (∫ u, f u ∂reference 2 Ω) =
      ∫ u, ∫ η : Spin 2, f (update u x η) ∂sphereLaw 2 ∂reference 2 Ω :=
  Stiffness.Mark.integral_resample (sphereLaw 2) x
    (h.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem exchange (x : ↥Ω) (Y : ℝ → Pattern 2 Ω → ℝ) (hy : Continuous (uncurry Y)) :
    (∫ t in (0:ℝ)..1, ∫ u, Y t u ∂reference 2 Ω) =
      ∫ u, (∫ t in (0:ℝ)..1, ∫ σ, Y t (update u x σ) ∂sphereLaw 2) ∂reference 2 Ω := by
  let G (p : unitInterval × Pattern 2 Ω) (σ : Spin 2) := Y p.1.val (update p.2 x σ)
  have hg : Continuous (uncurry G) :=
    hy.comp (((continuous_subtypeVal.comp continuous_fst).comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).update x continuous_snd))
  have h := continuous_parametric_integral_of_continuous (μ := sphereLaw 2) hg isCompact_univ
  simp only [Measure.restrict_univ] at h
  have hi : Integrable (fun z => ∫ σ, G z σ ∂sphereLaw 2)
      ((volume : Measure unitInterval).prod (reference 2 Ω)) :=
    h.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [← Disk.unit_integral]
  refine Eq.trans ?_ (integral_integral_swap (f := fun p u => ∫ σ, G (p,u) σ ∂sphereLaw 2) hi)
  exact integral_congr_ae (.of_forall fun p =>
    resample x (Y p.val) (hy.comp (continuous_const.prodMk continuous_id)))

/-- Scale an oriented coordinate integral without any restriction on
the sign or size of the multiplier. -/
theorem scale (x : Node Ω) (F : (Node Ω → ℝ) → ℝ) (v : Node Ω → ℝ)
    (a b : ℝ) (hx : v x = a * b) :
    v x * (∫ r in (0:ℝ)..v x, F (update v x r)) =
      a ^ 2 * (b * ∫ t in (0:ℝ)..b, F (update v x (a * t))) := by
  have he := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := b)
    (f := fun t => F (update v x t)) a
  rw [mul_zero] at he
  rw [hx, ← he]
  ring

end Sweep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end
