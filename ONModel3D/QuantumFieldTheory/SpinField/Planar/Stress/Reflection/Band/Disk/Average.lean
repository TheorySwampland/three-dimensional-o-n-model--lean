module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Disk.Site

/-! # Averaging an oriented coordinate sweep at one site -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open StatisticalMechanics MeasureTheory Function

variable {Ω : Finset Site}

namespace Sweep

theorem conditional (S T : Finset Site) (p : Node Ω → ℝ) (x : Node Ω)
    (F : (Node Ω → ℝ) → ℝ) (hF : Continuous F) (u : Pattern 2 Ω) :
    (∫ σ : Spin 2,
      value S T p (update u x.2 σ) x *
        (∫ r in (0 : ℝ)..value S T p (update u x.2 σ) x,
          F (update (value S T p (update u x.2 σ)) x r)) ∂sphereLaw 2) =
      p x ^ 2 * ∫ t in (0 : ℝ)..1, ∫ σ : Spin 2,
        density S T x t * F (value S T (shrink S T x t p) (update u x.2 σ)) ∂sphereLaw 2 := by
  by_cases hx : x.2.val ∈ S ∪ T
  · have hs := scale x F (value S T p u) (p x) 1 (by simp [value, angle, hx])
    have he (σ : Spin 2) : value S T p (update u x.2 σ) x = value S T p u x :=
      congrFun (fresh hx p u σ) x
    simp only [pinned hx, fresh hx, he, density, ite_eq_left hx, one_mul, integral_const,
      probReal_univ, one_smul]
    simpa only [one_mul] using hs
  obtain ⟨j, hj⟩ := exists_ne x.1
  let f := fun r b => F (pair S T p x u r b)
  have hc : Continuous (uncurry f) := hF.comp (pair_continuous S T p x u)
  have hs (σ : Spin 2) :
      value S T p (update u x.2 σ) x *
        (∫ r in (0 : ℝ)..value S T p (update u x.2 σ) x,
          F (update (value S T p (update u x.2 σ)) x r)) =
        p x ^ 2 * (|σ.val x.1| *
          ∫ r in (0 : ℝ)..|σ.val x.1|, f r |σ.val j|) := by
    rw [scale x F _ (p x) |σ.val x.1| (by simp [value, angle, hx])]
    simp only [horizontal hx hj.symm, f]
  simp only [hs, radial hx hj.symm, density, ite_eq_right hx, integral_const_mul]
  rw [disk _ _ hj.symm f hc]

end Sweep

/-- A fresh spin is integrated only at the selected site. The density
is one at a pinned site and t when both free coordinates are scaled. -/
theorem avg_update (S T : Finset Site) (p : Node Ω → ℝ) (x : Node Ω)
    (F : (Node Ω → ℝ) → ℝ) (hF : Continuous F) :
    avg S T p (fun u => u x * ∫ t in (0:ℝ)..u x, F (update u x t)) =
      p x ^ 2 * ∫ t in (0:ℝ)..1, density S T x t * avg S T (shrink S T x t p) F := by
  let X (u : Pattern 2 Ω) :=
    Sweep.value S T p u x *
      ∫ t in (0:ℝ)..Sweep.value S T p u x, F (update (Sweep.value S T p u) x t)
  let Y (t : ℝ) (u : Pattern 2 Ω) :=
    density S T x t * F (Sweep.value S T (shrink S T x t p) u)
  have hx : Continuous X := (continuous_sweep x F hF).comp (continuous_input S T p)
  have hy : Continuous (uncurry Y) :=
    ((continuous_density S T x).comp continuous_fst).mul
      (hF.comp (continuous_pi fun y =>
        (((continuous_apply y).comp (continuous_shrink S T x p)).comp continuous_fst).mul
          ((continuous_angle S T y).comp continuous_snd)))
  have he (t : ℝ) : density S T x t * avg S T (shrink S T x t p) F =
      ∫ u, Y t u ∂reference 2 Ω := (integral_const_mul _ _).symm
  change (∫ u, X u ∂reference 2 Ω) = _
  simp_rw [he]
  rw [Sweep.resample x.2 X hx, Sweep.exchange x.2 Y hy, ← integral_const_mul]
  exact integral_congr_ae (.of_forall (Sweep.conditional S T p x F hF))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end
