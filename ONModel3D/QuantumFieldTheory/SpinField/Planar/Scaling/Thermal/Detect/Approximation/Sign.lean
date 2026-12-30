module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation
import Mathlib.Tactic.Linarith

/-! If an observable is close to a bounded test on every exterior sign, the
update of their difference is small in second moment. The exterior sign is
the sign of this update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Critical MeasureTheory StatisticalMechanics
open Detect.Displacement.Report (wall estimate)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {X F : Observable} {r : ℕ} {d : ℝ}

theorem wall_square (hν : Row β ν) (hr : 0 < r) (hX : Gap.Report.Test X 1)
    (hF : Gap.Report.Test F 1) (hx : DependsOn X (box r : Set Site))
    (hf : DependsOn F (box r : Set Site))
    (h : ∀ Z : Observable, Gap.Report.Test Z 1 → DependsOn Z (cubeWall r : Set Site) →
      |(∫ σ, Z σ * X σ ∂ν.toMeasure) - ∫ σ, Z σ * F σ ∂ν.toMeasure| ≤ d) :
    (∫ σ, |wall β r (X - F) σ|^2 ∂ν.toMeasure) ≤ 2 * d := by
  let W := wall β r (X - F)
  have hb : IsBoundedObservable (X - F) := ⟨hX.1.sub hF.1,2,fun σ => by
    have h₁ := abs_le.mp (hX.2 σ)
    have h₂ := abs_le.mp (hF.2 σ)
    rw [Pi.sub_apply,abs_le]
    constructor <;> linarith⟩
  have hs : DependsOn (X - F) (box r : Set Site) := fun σ τ he => by
    rw [Pi.sub_apply,Pi.sub_apply,hx he,hf he]
  have hW : IsBoundedObservable W := (bounded_update hb) _
  have hw : DependsOn W (cubeWall r : Set Site) := wall_dependsOn hr hb.1 hs
  let Z : Observable := fun σ => if 0 ≤ W σ then 1 else -1
  have hZ : Gap.Report.Test Z 1 :=
    ⟨Measurable.ite (measurableSet_le measurable_const hW.1) measurable_const measurable_const,
      fun σ => by unfold Z; split_ifs <;> norm_num⟩
  have hz : DependsOn Z (cubeWall r : Set Site) := fun σ τ he => by
    unfold Z
    rw [hw he]
  have hZb : IsBoundedObservable Z := ⟨hZ.1,1,hZ.2⟩
  have ha (σ : SpinConfiguration 2) : W σ * Z σ = |W σ| := by
    unfold Z
    split_ifs with hp
    · rw [mul_one,abs_of_nonneg hp]
    · rw [mul_neg_one,abs_of_neg (not_le.mp hp)]
  have hi : (∫ σ, |W σ| ∂ν.toMeasure) ≤ d := by
    simp_rw [← ha]
    have hm := integral_gibbsAverage_mul (Λ := box (r-1)) hν.gibbs hb hZb fun σ η => by
      apply hz
      intro x hx
      have hn : x ∉ box (r-1) := (Finset.mem_sdiff.mp hx).2
      simp only [fillRegion,dite_eq_right hn]
    refine hm.trans_le (le_trans (le_of_eq ?_) ((le_abs_self _).trans (h Z hZ hz)))
    have hx₁ : IsBoundedObservable X := ⟨hX.1,1,hX.2⟩
    have hf₁ : IsBoundedObservable F := ⟨hF.1,1,hF.2⟩
    rw [← integral_sub ((hZb.mul hx₁).integrable ν) ((hZb.mul hf₁).integrable ν)]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [Pi.sub_apply]
    ring
  have he (σ : SpinConfiguration 2) : |W σ|^2 ≤ 2 * |W σ| := by
    rw [pow_two]
    refine mul_le_mul_of_nonneg_right (estimate (β := β) r (M := 2) (fun τ => ?_) σ)
      (abs_nonneg _)
    have h₁ := abs_le.mp (hX.2 τ)
    have h₂ := abs_le.mp (hF.2 τ)
    rw [Pi.sub_apply,abs_le]
    constructor <;> linarith
  refine (integral_mono ((Displacement.Odd.bounded_pow hW 2).integrable ν)
    ((Displacement.Odd.bounded_pow hW 1).integrable ν |>.congr (.of_forall fun σ => ?_)
      |>.const_mul 2) he).trans ?_
  · exact pow_one _
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hi (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation
end
