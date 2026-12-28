module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Low.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Trim

/-!
# A uniform truncation bound for the conditional mean

A large conditional mean costs at most a constant times the error
of comparing the punctured wall with the uncut wall.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

open Construction
open QFTInfra.Lattice.MaximalCorrelation (translate)

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {t s L : ℕ}
    {X H : Observable} {C a p : ℝ}

open Report

variable {D d M : ℝ}

theorem WallLoss.trim_le (hl : WallLoss ν q s D d) (hν : IsFreeBoundaryState betaChi ν)
    (ht : 0 < t) (hs : 8 * t < s) (hC : 0 ≤ C)
    (hcut : ExteriorWallBound ν q 0 t C) (hX : IsBoundedObservable X)
    (hx : DependsOn X (box t : Set Site)) (hM : 2 * (C * prediction X t) * D ≤ M) :
    let Y := gibbsAverage (box (s-1)) X
    (∫ σ, |Y σ - trim Y M σ| ∂ν.toMeasure) ≤ 2 * (C * prediction X t) * d := by
  intro Y
  let F : Observable := fun σ => if |Y σ| ≤ M then 0 else 1
  have hY := hX.gibbsAverage (box (s-1))
  have hy : DependsOn Y (cubeWall s : Set Site) :=
    wall_dependsOn (by omega) hX.1 (dependsOn_box_mono (by omega) hx)
  have hF : IsBoundedObservable F := by
    refine ⟨Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hY.1)
        measurable_const) measurable_const measurable_const, 1, fun σ => ?_⟩
    dsimp only [F]
    split <;> norm_num
  have hf : DependsOn F (cubeWall s : Set Site) := by
    intro σ τ hστ
    simp only [F, hy hστ]
  have hv (σ) : F σ = 0 ∨ F σ = 1 := by dsimp only [F]; split <;> simp
  have hu (σ) : |F σ| = F σ := by rcases hv σ with h | h <;> simp [h]
  have he (σ) : |Y σ - trim Y M σ| = |Y σ| * F σ := by
    dsimp only [trim, F]
    split <;> simp
  have ht' : IsBoundedObservable (fun σ => |Y σ|) := by
    obtain ⟨B, hB⟩ := hY.2
    exact ⟨continuous_abs.measurable.comp hY.1, B, fun σ => (abs_abs _).le.trans (hB σ)⟩
  have hpos := mul_nonneg hC (prediction_nonneg X t)
  have h₁ := vacuum_weight hν ht hs hcut hX hx hF hf
  simp_rw [hu] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (hl F hF.1 hf hv) hpos)
  have h₃ : 2 * (C * prediction X t) * D * (∫ σ, F σ ∂ν.toMeasure) ≤
      ∫ σ, |Y σ| * F σ ∂ν.toMeasure := by
    rw [← integral_const_mul]
    refine integral_mono ((hF.integrable ν).const_mul _) ((ht'.mul hF).integrable ν) ?_
    intro σ
    dsimp only [F]
    split
    · simp
    · exact mul_le_mul_of_nonneg_right (hM.trans (le_of_not_ge (by assumption))) zero_le_one
  simp_rw [he]
  dsimp only [Y] at h₃ ⊢
  linarith only [h₂, h₃]

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
