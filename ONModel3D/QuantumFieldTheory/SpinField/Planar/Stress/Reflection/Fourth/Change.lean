module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Ratio
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import Mathlib.Tactic.FieldSimp

/-! # A common wall density before and after the inner cut -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Construction StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

namespace Fourth

open Report WallGate WallGate.Angle

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {t s L : ℕ} {A C : ℝ}
    {φ : ℕ → ℕ} {X : Observable}

def density (ν : ProbabilityMeasure (SpinConfiguration 2)) (t s L : ℕ) : Observable :=
  fun σ => ratio (cubeWall s) ν (freeCube L) σ * (mass t ν / mass t (freeCube L))

theorem density_bounded (ν : ProbabilityMeasure (SpinConfiguration 2)) (t s L : ℕ) :
    IsBoundedObservable (density ν t s L) :=
  .of_continuous ((ratio_continuous _ _ _).mul continuous_const)

theorem density_support (ν : ProbabilityMeasure (SpinConfiguration 2)) (t s L : ℕ) :
    DependsOn (density ν t s L) (cubeWall s : Set Site) :=
  fun _ _ he => congrArg (· * _) (ratio_support _ _ _ he)

theorem ratio_cube (hν : IsFreeBoundaryState betaChi ν) (hsL : s < L)
    (hx : Measurable X) (hs : DependsOn X (cubeWall s : Set Site)) :
    (∫ σ, X σ * ratio (cubeWall s) ν (freeCube L) σ ∂ν.toMeasure) =
      ∫ σ, X σ ∂(freeCube L).toMeasure := by
  have hi : neighborhood (cubeWall s) ⊆ box (4 * L) :=
    (neighborhood_subset Finset.sdiff_subset).trans
      ((Critical.Activation.neighborhood_box _).trans (box_le_box (by omega)))
  exact integral_ratio (resamplesWindow_of_gibbs (free_isGibbs hν) _)
    (fun F => integral_resample_of_interior _ hi _ _ (observe F)) hx hs

theorem cut_identity (hν : IsFreeBoundaryState betaChi ν)
    (h : 4 * t + 1 < s) (hsL : s < L) (hφ : StrictMono φ)
    (hq : Tendsto (fun j => punctured t (φ j)) atTop (𝓝 q))
    (hx : IsBoundedObservable X) (hs : DependsOn X (cubeWall s : Set Site)) :
    (∫ σ, X σ * density ν t s L σ ∂q.toMeasure) =
      ∫ σ, X σ ∂(punctured t (4 * L)).toMeasure := by
  let p := freeCube L
  let ρ := ratio (cubeWall s) ν p
  have hr : IsBoundedObservable ρ := .of_continuous (ratio_continuous _ _ _)
  have hl : DependsOn ρ (cubeWall s : Set Site) := ratio_support _ _ _
  have hw : IsBoundedObservable (middle t s) := .of_continuous (middle_continuous h)
  have h₁ := middle_limit hν h hφ hq (hx.mul hr)
    (fun _ _ he => congrArg₂ (· * ·) (hs he) (hl he))
  have h₂ := middle_finite h (by omega : s < 4 * L) hx hs
  have h₃ := ratio_cube hν hsL (hx.mul hw).1
    (fun _ _ he => congrArg₂ (· * ·) (hs he) (middle_support h he))
  have he : mass t ν * (∫ σ, X σ * ρ σ ∂q.toMeasure) =
      mass t p * ∫ σ, X σ ∂(punctured t (4 * L)).toMeasure := by
    refine h₁.symm.trans (Eq.trans ?_ (h₃.trans h₂))
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_right_comm _ _ _)
  simp only [density, ← mul_assoc, integral_mul_const]
  rw [← mul_div_assoc, mul_comm _ (mass t ν)]
  exact (div_eq_iff (mass_pos t p).ne').mpr (he.trans (mul_comm _ _))

theorem change (hν : IsFreeBoundaryState betaChi ν)
    (h : 4 * t + 1 < s) (hsL : s < L) (hφ : StrictMono φ)
    (hq : Tendsto (fun j => punctured t (φ j)) atTop (𝓝 q))
    (hA : 0 < A) (ha : Cost betaChi (Arm.window t (4 * L)) (Arm.window t L) (cubeWall (4 * L)) A)
    (hAC : A ≤ C) :
    CutChange ν q (punctured t (4 * L)) s L (density ν t s L) C := by
  refine ⟨density_bounded _ _ _ _, density_support _ _ _ _,
    fun _ => cut_identity hν h hsL hφ hq, ?_⟩
  intro F hf hs hp
  simp only [density, ← mul_assoc, integral_mul_const, ratio_cube hν hsL hf.1 hs]
  rw [mul_assoc, mul_left_comm]
  refine le_mul_of_one_le_right (integral_nonneg hp) ?_
  rw [← mul_div_assoc, one_le_div (mass_pos t (freeCube L))]
  exact (mass_control hν h hsL hφ hq hA ha).trans
    (mul_le_mul_of_nonneg_right hAC (mass_pos _ _).le)

end Fourth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
