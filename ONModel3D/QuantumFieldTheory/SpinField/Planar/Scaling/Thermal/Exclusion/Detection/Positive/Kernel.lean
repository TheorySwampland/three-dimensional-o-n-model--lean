module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallKernel
public import ONModel3D.StatisticalMechanics.CenterPlane.BoxMirror
import Mathlib.MeasureTheory.Integral.Prod

/-! A continuous nonnegative kernel on a finite square of spins.
The quadratic bound uses Haar measure on the square. Its constant
does not depend on the number of reflected half-space variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

abbrev Config (I : Type) := I → Spin 2
abbrev prior (I : Type) [Fintype I] := spinProduct 2 I

structure Kernel (I : Type) where
  value : Config I × Config I → ℝ
  continuous : Continuous value
  positive : ∀ z, 0 ≤ value z

variable {I J : Type} [Fintype I] [Fintype J]

theorem continuous_integral {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    [LocallyCompactSpace T] {f : T → Config I → ℝ} (hc : Continuous (uncurry f)) :
    Continuous fun x => ∫ y, f x y ∂prior I := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := prior I) hc isCompact_univ

theorem swap {f : Config I → Config J → ℝ} (hc : Continuous (uncurry f)) :
    (∫ x, ∫ y, f x y ∂prior J ∂prior I) =
      ∫ y, ∫ x, f x y ∂prior I ∂prior J :=
  integral_integral_swap (hc.integrable_of_hasCompactSupport (.of_compactSpace _))

namespace Kernel

def act (K : Kernel I) (g : Config I → ℝ) (x : Config I) :=
  ∫ y, K.value (x,y) * g y ∂prior I

def Bound (K : Kernel I) (M : ℝ) : Prop :=
  ∀ g : Config I → ℝ, Continuous g →
    (∫ x, K.act g x * g x ∂prior I) ≤ M * ∫ x, g x * g x ∂prior I

theorem cont_act (K : Kernel I) {g : Config I → ℝ} (h : Continuous g) :
    Continuous (K.act g) :=
  continuous_integral (K.continuous.mul (h.comp continuous_snd))

theorem cont_apply (K : Kernel I) {G : Config I → Config J → ℝ}
    (h : Continuous (uncurry G)) :
    Continuous (uncurry fun x η => K.act (fun y => G y η) x) := by
  refine continuous_integral (f := fun p : Config I × Config J =>
    fun y => K.value (p.1,y) * G y p.2) ?_
  exact (K.continuous.comp ((continuous_fst.fst).prodMk continuous_snd)).mul
    (h.comp (continuous_snd.prodMk (continuous_fst.snd)))

private theorem pair {F G : Config I → Config J → ℝ}
    (hf : Continuous (uncurry F)) (hg : Continuous (uncurry G)) :
    (∫ η, ∫ ζ, ∫ x, F x η * G x ζ ∂prior I ∂prior J ∂prior J) =
      ∫ x, (∫ η, F x η ∂prior J) * ∫ ζ, G x ζ ∂prior J ∂prior I := by
  have hu (η : Config J) :
      (∫ ζ, ∫ x, F x η * G x ζ ∂prior I ∂prior J) =
        ∫ x, F x η * ∫ ζ, G x ζ ∂prior J ∂prior I := by
    rw [swap (f := fun ζ x => F x η * G x ζ) (by
      exact (hf.comp (continuous_snd.prodMk continuous_const)).mul
        (hg.comp (continuous_snd.prodMk continuous_fst)))]
    simp_rw [integral_const_mul]
  simp_rw [hu]
  rw [swap (f := fun η x => F x η * ∫ ζ, G x ζ ∂prior J) (by
    exact (hf.comp (continuous_snd.prodMk continuous_fst)).mul
      ((continuous_integral hg).comp continuous_snd))]
  simp_rw [integral_mul_const]

theorem Bound.average {K : Kernel I} {M : ℝ} (h : K.Bound M)
    {G : Config I → Config J → ℝ} (hg : Continuous (uncurry G)) :
    0 ≤ ∫ η, ∫ ζ, ∫ x,
      (M * G x η - K.act (fun y => G y η) x) * G x ζ ∂prior I ∂prior J ∂prior J := by
  let F (x : Config I) (η : Config J) := M * G x η - K.act (fun y => G y η) x
  have hf : Continuous (uncurry F) :=
    (continuous_const.mul hg).sub (K.cont_apply hg)
  let g (x : Config I) := ∫ η, G x η ∂prior J
  have hc : Continuous g := continuous_integral hg
  have hh (x : Config I) : (∫ η, F x η ∂prior J) = M * g x - K.act g x := by
    have hi : Continuous (fun η => K.act (fun y => G y η) x) :=
      (K.cont_apply hg).comp (continuous_const.prodMk continuous_id)
    have hj : Continuous (fun η => M * G x η) :=
      continuous_const.mul (hg.comp (continuous_const.prodMk continuous_id))
    unfold F
    rw [integral_sub (hj.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hi.integrable_of_hasCompactSupport (.of_compactSpace _)),integral_const_mul]
    refine congrArg (M * g x - ·) ?_
    unfold act
    rw [swap (f := fun η y => K.value (x,y) * G y η) (by
      exact (K.continuous.comp (continuous_const.prodMk continuous_snd)).mul
        (hg.comp (continuous_snd.prodMk continuous_fst)))]
    simp_rw [integral_const_mul]
    rfl
  rw [pair hf hg]
  simp_rw [hh, sub_mul, mul_assoc M]
  have hi : Continuous (fun x => M * (g x * g x)) := continuous_const.mul (hc.mul hc)
  change 0 ≤ ∫ x, (M * (g x * g x) - K.act g x * g x) ∂prior I
  have hj : Continuous (fun x => K.act g x * g x) := (K.cont_act hc).fun_mul hc
  rw [integral_sub (hi.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hj.integrable_of_hasCompactSupport (.of_compactSpace _)),integral_const_mul]
  exact sub_nonneg.mpr (h g hc)

end Kernel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
