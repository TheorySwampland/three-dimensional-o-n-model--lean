module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Vacuum

/-!
# Comparison after inner and outer cuts

The density of the outer change is tested on the graph with its inner
cut already made. Its positive excess has small first moment there.
A second use of the inner cut controls that excess against the signed
observable. No bound on an inverse inner density enters the argument.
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

variable {Q : ProbabilityMeasure (SpinConfiguration 2)} {ρ : Observable} {D d : ℝ}

/-- The same wall density changes the cut law exactly and controls
the uncut wall law up to a partition function ratio. -/
structure CutChange (ν q Q : ProbabilityMeasure (SpinConfiguration 2))
    (s L : ℕ) (ρ : Observable) (C : ℝ) : Prop where
  bounded : IsBoundedObservable ρ
  support : DependsOn ρ (cubeWall s : Set Site)
  cut : ∀ F : Observable, IsBoundedObservable F → DependsOn F (cubeWall s : Set Site) →
    (∫ σ, F σ * ρ σ ∂q.toMeasure) = ∫ σ, F σ ∂Q.toMeasure
  full : ∀ F : Observable, IsBoundedObservable F → DependsOn F (cubeWall s : Set Site) →
    (∀ σ, 0 ≤ F σ) → (∫ σ, F σ ∂(freeCube L).toMeasure) ≤
      C * ∫ σ, F σ * ρ σ ∂ν.toMeasure

/-- One-sided loss on all events measurable at the middle wall. -/
def WallLoss (q Q : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (D d : ℝ) : Prop :=
  ∀ F : Observable, Measurable F → DependsOn F (cubeWall s : Set Site) →
    (∀ σ, F σ = 0 ∨ F σ = 1) →
      (∫ σ, F σ ∂Q.toMeasure) ≤ D * (∫ σ, F σ ∂q.toMeasure) + d

def excess (ρ : Observable) (D : ℝ) : Observable := fun σ => max (ρ σ - D) 0

theorem excess_bounded (hρ : IsBoundedObservable ρ) (D : ℝ) :
    IsBoundedObservable (excess ρ D) := by
  obtain ⟨B, hB⟩ := hρ.2
  refine ⟨(hρ.1.sub measurable_const).max measurable_const, |B| + |D|, fun σ => ?_⟩
  rw [excess, abs_of_nonneg (le_max_right _ _)]
  rw [sub_eq_add_neg]
  exact max_le (add_le_add ((le_abs_self _).trans
    ((hB σ).trans (le_abs_self B))) (neg_le_abs D)) (by positivity)

theorem CutChange.excess_le (h : CutChange ν q Q s L ρ C) (hl : WallLoss q Q s D d) :
    (∫ σ, |excess ρ D σ| ∂q.toMeasure) ≤ d := by
  let F : Observable := fun σ => if D < ρ σ then 1 else 0
  have hf : IsBoundedObservable F := by
    refine ⟨Measurable.ite (measurableSet_lt measurable_const h.bounded.1)
      measurable_const measurable_const, 1, fun σ => ?_⟩
    dsimp only [F]
    split <;> norm_num
  have hs : DependsOn F (cubeWall s : Set Site) := by
    intro σ τ hστ
    simp only [F, h.support hστ]
  have hv : ∀ σ, F σ = 0 ∨ F σ = 1 := by intro σ; dsimp only [F]; split <;> simp
  have he (σ) : |excess ρ D σ| = F σ * ρ σ - D * F σ := by
    rw [excess, abs_of_nonneg (le_max_right _ _)]
    dsimp only [F]
    split
    · rw [max_eq_left (sub_nonneg.mpr (by exact le_of_lt (by assumption))), one_mul, mul_one]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt (by assumption))), zero_mul, mul_zero,
        sub_zero]
  simp_rw [he]
  rw [integral_sub ((hf.mul h.bounded).integrable q) ((hf.integrable q).const_mul D),
    integral_const_mul, h.cut F hf hs, sub_le_iff_le_add']
  exact hl F hf.1 hs hv

/-- The cut comparison at a fixed pair of radii. -/
theorem CutChange.prediction_le (h : CutChange ν q Q s L ρ C)
    (hν : IsFreeBoundaryState betaChi ν) (hc : 0 ≤ C)
    (hd : 0 ≤ D) (hl : WallLoss q Q s D d)
    (ht : 0 < t) (hts : 8 * t < s) (hsL : s ≤ L)
    (hcut : ExteriorWallBound ν q 0 t C)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box t : Set Site)) :
    prediction X L ≤ C * (D * vacuum ν X t + C * prediction X t * d) := by
  let W : Observable := fun σ => |gibbsAverage (box (s - 1)) X σ|
  have hW : IsBoundedObservable W := by
    obtain ⟨hu, B, hB⟩ := hX.gibbsAverage (box (s - 1))
    exact ⟨continuous_abs.measurable.comp hu, B, fun σ => (abs_abs _).le.trans (hB σ)⟩
  have hxs := dependsOn_box_mono (by omega : t ≤ s) hx
  have hw : DependsOn W (cubeWall s : Set Site) :=
    fun _ _ hστ => congrArg abs (wall_dependsOn (by omega : 0 < s) hX.1 hxs hστ)
  have hz (σ) : 0 ≤ W σ := abs_nonneg _
  have he := excess_bounded h.bounded D
  have hs : DependsOn (excess ρ D) (cubeWall s : Set Site) := by
    intro σ τ hστ
    simp only [excess, h.support hστ]
  refine (prediction_le_update (by omega : 0 < L) hsL hX).trans
    ((h.full W hW hw hz).trans (mul_le_mul_of_nonneg_left ?_ hc))
  calc
    _ ≤ ∫ σ, D * W σ + W σ * excess ρ D σ ∂ν.toMeasure := by
      refine integral_mono ((hW.mul h.bounded).integrable ν)
        (((hW.integrable ν).const_mul D).add ((hW.mul he).integrable ν)) fun σ => ?_
      rw [mul_comm D, ← mul_add]
      exact mul_le_mul_of_nonneg_left
        ((sub_le_iff_le_add'.mp (le_max_left (ρ σ - D) 0))) (hz σ)
    _ ≤ _ := by
      rw [integral_add ((hW.integrable ν).const_mul D) ((hW.mul he).integrable ν),
        integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (vacuum_mono hν ht (by omega : t ≤ s) hX hxs) hd)
        ((vacuum_weight hν ht hts hcut hX hx he hs).trans
          (mul_le_mul_of_nonneg_left (h.excess_le hl) (mul_nonneg hc (prediction_nonneg _ _))))


end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
