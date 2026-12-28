module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Fill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Inner
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-!
# A signed representation on the prescribed free annulus

The near weight absorbs the inserted observable and its first free
prediction. The nonnegative far weight restores the full-lattice
exterior. Both can be chosen independently of the intervening test.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open Critical NonGaussian MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace

variable {A s m : ℕ} {π : ProbabilityMeasure (Pattern 2 (annulus A s))}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {noise : ProbabilityMeasure ℝ}
    {a : Fin m → Site → SpinSpace 2} {C D : ℝ}

open Construction StatisticalMechanics
variable {t L : ℕ} {X H : Observable}

def window (A s : ℕ) : Finset Site := box (2 * A * s) \ box s

theorem shell_window (hA : 1 ≤ A) (s : ℕ) : shell (A*s) ⊆ window A s := by
  rw [window, mul_assoc]
  exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Cut.box_subset
    (Nat.le_mul_of_pos_left _ hA))

theorem window_annulus (A s : ℕ) : window A s ⊆ annulus A s :=
  Finset.sdiff_subset_sdiff (Cut.box_subset (Nat.mul_le_mul_right s (by omega)))
    (Cut.box_subset (by omega))

theorem window_box (A s : ℕ) : window A s ⊆ box (2 * (A * s)) := by
  rw [window, mul_assoc]
  exact Finset.sdiff_subset

theorem joint (hν : IsFreeBoundaryState betaChi ν) (hπ : IsAnnulusLaw A s π)
    (hA : 1 ≤ A) (ht : 0 < t) (hts : t ≤ s)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hi : InnerBound A s t C) (ho : OuterBound ν (A*s) D)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box t : Set Site)) :
    ∃ (f : Values s → ℝ) (g : Values (A*s) → ℝ),
      Test f (C * prediction X t) ∧ Test g D ∧ (∀ v, 0 ≤ g v) ∧
      ∀ H, IsBoundedObservable H → DependsOn H (window A s : Set Site) →
        pairing ν X H = ∫ σ, f (read s σ) * g (read (A*s) σ) *
          H (fillRegion (annulus A s) (exterior 0) σ) ∂π.toMeasure := by
  have hs := ht.trans_le hts
  have hAs := Nat.le_mul_of_pos_left s hA
  obtain ⟨F, hF, hf, hF', hi'⟩ := hi.weight hA ht hts hc hX hx
  obtain ⟨G, hG, hg, hgn, hG', ho'⟩ := ho.weight hν (hs.trans_le hAs) hd
  refine ⟨F ∘ inflate, G ∘ inflate,
    ⟨hF.1.comp (inflate_measurable s), fun _ => hF' _⟩,
    ⟨hG.1.comp (inflate_measurable _), fun _ => hG' _⟩, fun _ => hgn _, fun H hH hh => ?_⟩
  have hx' := dependsOn_box_mono (show t ≤ 2 * (A * s) by omega) hx
  have hh' := hh.mono (Finset.coe_subset.mpr (window_box A s))
  have he := ho' _ (hX.mul hH) fun _ _ hστ => congrArg₂ (· * ·) (hx' hστ) (hh' hστ)
  have hW : window A s ⊆ box (4*A*s) \ box s :=
    Finset.sdiff_subset_sdiff (Cut.box_subset (Nat.mul_le_mul_right s (by omega)))
      (Finset.Subset.refl _)
  have hh'' := hh.mono (Finset.coe_subset.mpr hW)
  have hg' := hg.mono (Finset.coe_subset.mpr ((shell_window hA s).trans hW))
  have he' := hi' _ (hH.mul hG) fun _ _ hστ => congrArg₂ (· * ·) (hh'' hστ) (hg' hστ)
  simp only [mul_assoc] at he
  refine he.trans (he'.trans ?_)
  rw [annulus_integral hπ (hF.mul (hH.mul hG)).1]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only [Function.comp_apply]
  rw [inflate_read (near_shell hA s) hf, inflate_read (far_shell hA s) hg]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
