module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Functional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.PairBound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Update
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import Mathlib.Tactic.Linarith

/-!
# A bounded signed reading of the outer shell

The distant insertion defines a bounded functional on the observed
shell. Resampling the center extends its representation to every
reading of the entire central cube.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Critical NonGaussian StatisticalMechanics MeasureTheory Filter
open Construction
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {r : ℕ} {x : Site} {X F : Observable} {C : ℝ}

theorem outside_support_shift (hx : 16 * ((2*r : ℕ) : ℝ) < ‖x‖)
    (hs : DependsOn X (box (2*r) : Set Site)) :
    DependsOn (fun σ => X (moveSpin x σ)) (↑(box r) : Set Site)ᶜ := by
  intro σ τ e
  refine hs fun u hu => e (x+u) ?_
  intro hm
  have h₁ := mem_box_norm.mp (show x+u ∈ box r from hm)
  have h₂ := mem_box_norm.mp (show u ∈ box (2*r) from hu)
  have h₃ := norm_sub_le (x+u) u
  rw [add_sub_cancel_right] at h₃
  push_cast at hx h₂
  linarith [Nat.cast_nonneg (α := ℝ) r]

theorem from_shell (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hX : IsBoundedObservable X) (hx : DependsOn X (↑(box r) : Set Site)ᶜ) (hC : 0 ≤ C)
    (hb : ∀ F, IsBoundedObservable F → DependsOn F (shell r : Set Site) →
      |∫ σ, X σ * F σ ∂ν.toMeasure| ≤ C * ∫ σ, |F σ| ∂(freeCube r).toMeasure) :
    ∃ g : Observable, IsBoundedObservable g ∧ DependsOn g (shell r : Set Site) ∧
      (∀ σ, |g σ| ≤ C) ∧ ∀ F, IsBoundedObservable F → DependsOn F (box (2*r) : Set Site) →
      (∫ σ, F σ * X σ ∂ν.toMeasure) = ∫ σ, F σ * g σ ∂(freeCube r).toMeasure := by
  obtain ⟨g,hg,hs,hb',he⟩ := localized_density hX hC hb
  refine ⟨g,hg,hs,hb',fun F hF hf => ?_⟩
  have hy : DependsOn (gibbsAverage (box r) F) (shell r : Set Site) := by
    refine (gibbsAverage_dependsOn hF.1 hf _).mono (Finset.coe_subset.mpr
      (Finset.sdiff_subset_sdiff (Finset.union_subset (Finset.Subset.refl _) ?_)
        (Finset.Subset.refl _)))
    exact (Activation.neighborhood_box _).trans (Cut.box_subset (by omega))
  have h₁ := integral_gibbsAverage_mul (Λ := box r) (free_isGibbs hν) hF hX
    (fun _ _ => hx fun _ e => dite_eq_right e)
  have h₂ := Report.integral_free_update (freeCube_interior hr le_rfl) hF hg
    (hs.mono fun _ e => (Finset.mem_sdiff.mp e).2)
  have h := he _ (hF.gibbsAverage _) hy
  rw [← h₁]
  refine Eq.trans ?_ h₂.symm
  simpa only [mul_comm (X _), mul_comm (g _)] using! h

theorem outer_weight (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ x : Site, 16 * ((2*r : ℕ) : ℝ) < ‖x‖ →
      ∀ X : Observable, IsBoundedObservable X → DependsOn X (box (2*r) : Set Site) →
      ∃ g : Observable, IsBoundedObservable g ∧ DependsOn g (shell r : Set Site) ∧
        (∀ σ, |g σ| ≤ C * prediction X (2*r)) ∧
        ∀ F, IsBoundedObservable F → DependsOn F (box (2*r) : Set Site) →
          (∫ σ, F σ * X (moveSpin x σ) ∂ν.toMeasure) =
            ∫ σ, F σ * g σ ∂(freeCube r).toMeasure := by
  obtain ⟨C, hC, hh⟩ := far_bound hν ht
  refine ⟨C,hC,?_⟩
  filter_upwards [hh, eventually_gt_atTop 0] with r hr h x hx X hX hs
  exact from_shell hν h (hX.translate x) (outside_support_shift hx hs)
    (mul_nonneg hC.le (prediction_nonneg _ _)) fun F hF hf =>
      hr x hx X hX hs F hF (hf.mono (Finset.coe_subset.mpr Finset.sdiff_subset))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
