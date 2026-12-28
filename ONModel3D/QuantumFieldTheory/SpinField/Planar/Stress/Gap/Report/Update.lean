module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Annulus
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Region
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Regularize

/-!
# The signed inner density after deletion

The conditional expectation of a strictly positive finite change
of measure is strictly positive. Its reciprocal is used at a single
finite volume only. The uniform estimates will follow from domination
of the two observed walls.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open scoped Topology InnerProductSpace

variable {I Ω Λ : Finset Site} {X : Observable}

open LayerBridge.Surface Construction

variable {s : ℕ} {H : Observable}

theorem free_updates (h : neighborhood Λ ⊆ Ω) : Updates betaChi Λ (freeLaw Ω) :=
  updates_iff.mpr (integral_resample_of_interior betaChi h 0 (exterior 0))

theorem integral_free_update (h : neighborhood Λ ⊆ Ω)
    (hX : IsBoundedObservable X) (hH : IsBoundedObservable H)
    (he : DependsOn H (↑Λ : Set Site)ᶜ) :
    (∫ σ, X σ * H σ ∂(freeLaw Ω).toMeasure) =
      ∫ σ, gibbsAverage Λ X σ * H σ ∂(freeLaw Ω).toMeasure := by
  rw [(free_updates h).integral ((hX.mul hH).integrable _)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change gibbsAverage Λ (fun τ => X τ * H τ) σ = _
  have hh (η : Pattern 2 Λ) : H (fillRegion Λ σ η) = H σ := by
    apply he
    intro x hx
    exact dite_eq_right (show x ∉ Λ from hx)
  simp only [gibbsAverage_finite hX.1, gibbsAverage_finite (hX.mul hH).1,
    ← integral_patternLaw, hh, integral_mul_const]

theorem shell_updates (hs : 0 < s) (hΩ : box (2 * s) ⊆ Ω) :
    Updates betaChi (box s) (freeLaw Ω) :=
  free_updates ((Activation.neighborhood_box _).trans ((Cut.box_subset (by omega)).trans hΩ))

theorem on_shell (hs : 0 < s) (hX : Measurable X) (hx : DependsOn X (box s : Set Site)) :
    DependsOn (gibbsAverage (box s) X) (shell s : Set Site) := by
  have he := wall_dependsOn (Nat.succ_pos s) hX
    (dependsOn_box_mono (Nat.le_succ _) hx)
  rw [Nat.succ_sub_one] at he
  exact he.mono (Finset.coe_subset.mpr
    (Finset.sdiff_subset_sdiff (Cut.box_subset (by omega)) (Finset.Subset.refl _)))

theorem integral_holeWeight_pos (I : Finset Site) (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    0 < ∫ σ, holeWeight I σ ∂ν.toMeasure := by
  have hi := (IsBoundedObservable.of_continuous (holeWeight_continuous I)).integrable ν
  rw [integral_pos_iff_support_of_nonneg (fun σ => (holeWeight_pos I σ).le) hi,
    show Function.support (holeWeight I) = Set.univ from
      Set.eq_univ_of_forall fun σ => (holeWeight_pos I σ).ne']
  simp

theorem signed_inner (hi : neighborhood I ⊆ box s) (hs : 0 < s) (hΩ : box (2 * s) ⊆ Ω)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box s : Set Site)) :
    ∃ F : Observable, IsBoundedObservable F ∧ DependsOn F (shell s : Set Site) ∧
      ∀ H, IsBoundedObservable H → DependsOn H (↑(Ω \ box s) : Set Site) →
        (∫ σ, X σ * H σ ∂(freeLaw Ω).toMeasure) =
          ∫ σ, F σ * H σ ∂(freeLaw (Ω \ I)).toMeasure := by
  let U := gibbsAverage (box s) (holeWeight I)
  let Y := gibbsAverage (box s) X
  let m := ∫ σ, holeWeight I σ ∂(freeLaw Ω).toMeasure
  let F : Observable := fun σ => m * Y σ / U σ
  have hu (σ) : 0 < U σ := integral_holeWeight_pos I (updateLaw betaChi (box s) σ)
  have hm : 0 < m := integral_holeWeight_pos I (freeLaw Ω)
  have hw := IsBoundedObservable.of_continuous (holeWeight_continuous I)
  have hd := (holeWeight_support I).mono (Finset.coe_subset.mpr hi)
  have hF : IsBoundedObservable F :=
    .of_continuous ((continuous_const.mul (Shell.continuous_gibbsAverage hX hx)).div
      (Shell.continuous_gibbsAverage hw hd) fun σ => (hu σ).ne')
  have hf : DependsOn F (shell s : Set Site) := by
    intro σ τ hστ
    simp only [F, U, Y, on_shell hs hX.1 hx hστ, on_shell hs hw.1 hd hστ]
  refine ⟨F, hF, hf, fun H hH hH' => ?_⟩
  have hΛ : neighborhood (box s) ⊆ Ω :=
    (Activation.neighborhood_box _).trans ((Cut.box_subset (by omega)).trans hΩ)
  have hi' := hi.trans ((subset_neighborhood _).trans hΛ)
  have hh := (subset_neighborhood I).trans hi
  have ht : DependsOn (fun σ => F σ * H σ) (↑(Ω \ box s) : Set Site) := by
    have hh' := hf.mono (Finset.coe_subset.mpr
      (Finset.sdiff_subset_sdiff hΩ (Finset.Subset.refl (box s))))
    exact fun _ _ he => congrArg₂ (· * ·) (hh' he) (hH' he)
  have he := integral_holeWeight hi' (hF.mul hH)
    (ht.mono (Finset.coe_subset.mpr (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hh)))
  have ha := integral_free_update hΛ hX hH
    (hH'.mono fun _ h => (Finset.mem_sdiff.mp h).2)
  have hb := integral_free_update hΛ hw (hF.mul hH)
    (ht.mono fun _ h => (Finset.mem_sdiff.mp h).2)
  apply mul_left_cancel₀ hm.ne'
  rw [ha, ← he, ← integral_const_mul]
  simp_rw [mul_comm _ (holeWeight I _)]
  rw [hb]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change m * (Y σ * H σ) = U σ * (m * Y σ / U σ * H σ)
  rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (hu σ).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
