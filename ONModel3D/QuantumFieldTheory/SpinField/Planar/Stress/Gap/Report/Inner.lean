module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Trim
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-!
# Inner wall transfer on the annulus

The unrestricted inner density can depend badly on the size of the
finite region. We use simultaneous domination at the inner prediction
wall and the first observed shell to choose its bounded version.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open scoped Topology InnerProductSpace

variable {I Ω Λ : Finset Site} {X : Observable}

open Construction

variable {A s t : ℕ} {C : ℝ}

def InnerBound (A s t : ℕ) (C : ℝ) : Prop :=
  ∀ Y H, IsBoundedObservable Y → DependsOn Y (cubeWall t : Set Site) →
    IsBoundedObservable H → DependsOn H (shell s : Set Site) →
      (∫ σ, |Y σ| * |H σ| ∂(freeCube (A * s)).toMeasure) ≤
        C * (∫ σ, |Y σ| ∂(freeCube t).toMeasure) *
          ∫ σ, |H σ| ∂(freeLaw (annulus A s)).toMeasure

theorem InnerBound.estimate (hb : InnerBound A s t C) (ha : 1 ≤ A) (ht : 0 < t) (hts : t ≤ s)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box t : Set Site))
    {H : Observable} (hH : IsBoundedObservable H) (he : DependsOn H (shell s : Set Site)) :
    |∫ σ, X σ * H σ ∂(freeCube (A * s)).toMeasure| ≤
      C * prediction X t * ∫ σ, |H σ| ∂(freeLaw (annulus A s)).toMeasure := by
  have hts' := hts.trans (Nat.le_mul_of_pos_left s ha)
  have h := freeCube_interior (ht.trans_le hts') ((Nat.sub_le t 1).trans hts')
  have hdep : DependsOn H (↑(box (t - 1)) : Set Site)ᶜ := by
    refine he.mono fun _ hu hm => ?_
    exact (Finset.mem_sdiff.mp hu).2 (Cut.box_subset ((Nat.sub_le t 1).trans hts) hm)
  change |∫ σ, X σ * H σ ∂(freeLaw (box (4 * (A * s)))).toMeasure| ≤ _
  rw [integral_free_update h hX hH hdep, prediction_wall hX.1]
  refine abs_integral_le_integral_abs.trans ?_
  simp only [abs_mul]
  exact hb _ _ (hX.gibbsAverage _) (wall_dependsOn ht hX.1 hx) hH he

theorem InnerBound.weight (hb : InnerBound A s t C) (ha : 1 ≤ A) (ht : 0 < t) (hts : t ≤ s)
    (hc : 0 ≤ C) (hX : IsBoundedObservable X) (hx : DependsOn X (box t : Set Site)) :
    ∃ F : Observable, IsBoundedObservable F ∧ DependsOn F (shell s : Set Site) ∧
      (∀ σ, |F σ| ≤ C * prediction X t) ∧
      ∀ H, IsBoundedObservable H →
        DependsOn H (↑(box (4 * A * s) \ box s) : Set Site) →
        (∫ σ, X σ * H σ ∂(freeCube (A * s)).toMeasure) =
          ∫ σ, F σ * H σ ∂(freeLaw (annulus A s)).toMeasure := by
  have hs := ht.trans_le hts
  have hi : neighborhood (box (s / 2)) ⊆ box s :=
    (Activation.neighborhood_box _).trans (Cut.box_subset (by omega))
  have hΩ : box (2 * s) ⊆ box (4 * A * s) :=
    Cut.box_subset (Nat.mul_le_mul_right s (by omega))
  obtain ⟨F, hF, hf, he⟩ := signed_inner hi hs hΩ hX (dependsOn_box_mono hts hx)
  have hvol : freeCube (A*s) = freeLaw (box (4*A*s)) := by
    rw [mul_assoc]
    rfl
  have hd : 0 ≤ C * prediction X t := mul_nonneg hc (prediction_nonneg _ _)
  have hh : trim F (C * prediction X t) =ᵐ[(freeLaw (annulus A s)).toMeasure] F := by
    refine trim_ae hF hf fun H hH hs' => ?_
    have he' := he H hH (hs'.mono (Finset.coe_subset.mpr
      (Finset.sdiff_subset_sdiff hΩ (Finset.Subset.refl _))))
    have h := hb.estimate ha ht hts hX hx hH hs'
    rw [hvol, he'] at h
    exact h
  refine ⟨_, trim_bounded hF hd, trim_support hf _, trim_le _ hd, fun H hH hdep => ?_⟩
  rw [hvol, he H hH hdep]
  exact integral_congr_ae (hh.mono fun σ hσ => congrArg (· * H σ) hσ.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
