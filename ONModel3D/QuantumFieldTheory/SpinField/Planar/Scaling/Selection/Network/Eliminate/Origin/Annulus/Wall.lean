module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Annulus.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Annulus.Density
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Replace a true lattice wall reading by a bounded annular report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Annulus

open Critical NonGaussian MeasureTheory ProbabilityTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap Stress.Fixed.Gap.Report

local notation "Ω" => SpinConfiguration 2

variable {A s t m N : ℕ} {C D : ℝ} {X H : Observable}
  {π : ProbabilityMeasure (Pattern 2 (annulus A s))} {ν : ProbabilityMeasure Ω}
  {noise : ProbabilityMeasure ℝ} {a : Fin m → Site → SpinSpace 2}

private theorem integral_wall {f : Values s → ℝ} {g : Values (A*s) → ℝ}
    (hA : 1 ≤ A) (hH : DependsOn H (shell (A*s) : Set Site)) :
    (∫ ω, f (read s ω.1)*g (read (A*s) ω.1)*H (inflate (read (A*s) ω.1))
      ∂π.toMeasure.prod (noiseLaw noise m)) =
      ∫ σ, f (read s σ)*g (read (A*s) σ)*H (fillRegion (annulus A s) (exterior 0) σ)
        ∂π.toMeasure := by
  let Q := fun σ : Pattern 2 (annulus A s) =>
    f (read s σ)*g (read (A*s) σ)*H (fillRegion (annulus A s) (exterior 0) σ)
  have h (σ : Pattern 2 (annulus A s)) :=
    inflate_read (far_shell hA s) hH (σ := σ)
  simp_rw [h]
  change (∫ ω, Q ω.1 ∂π.toMeasure.prod (noiseLaw noise m)) = _
  rw [integral_fun_fst,probReal_univ,one_smul]

theorem wall (hν : IsFreeBoundaryState betaChi ν) (hπ : IsAnnulusLaw A s π)
    (hA : 1 ≤ A) (ht : 0 < t) (hts : t ≤ s) (hN : A*s < N) (hN' : N ≤ 2*(A*s))
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hi : InnerBound A s t C) (ho : OuterBound ν (A*s) D)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box t : Set Site))
    (hH : Test H 1) (hHwall : DependsOn H (cubeWall N : Set Site)) :
    ∃ w : (Fin m → ℝ) → ℝ, Test w 1 ∧
      |pairing ν X H - pairing ν X (average A s noise a w)| ≤
        4*(C*prediction X t*D)*matchingError A s π noise a ∧
      (∫ σ, (average A s noise a w σ)^2 ∂ν.toMeasure) ≤
        (∫ σ, H σ^2 ∂ν.toMeasure) + 4*(C*D)*matchingError A s π noise a := by
  have hHshell : DependsOn H (shell (A*s) : Set Site) :=
    hHwall.mono (Finset.coe_subset.mpr (Finset.sdiff_subset_sdiff (Cut.box_subset hN')
      (Cut.box_subset (by omega))))
  have hHb : IsBoundedObservable H := ⟨hH.1,1,hH.2⟩
  have hH₂ : DependsOn (fun σ => H σ^2) (shell (A*s) : Set Site) :=
    fun _ _ h => congrArg (·^2) (hHshell h)
  obtain ⟨f,f₀,g,hf,hf₀,hg,hfpos,hgpos,hpair,hlaw⟩ :=
    Annulus.joint hν hπ hA ht hts hc hd hi ho hX hx
  let Q := π.toMeasure.prod (noiseLaw noise m)
  let near := fun ω : Pattern 2 (annulus A s) × (Fin m → ℝ) => read s ω.1
  let far := fun ω : Pattern 2 (annulus A s) × (Fin m → ℝ) => read (A*s) ω.1
  let F := H ∘ inflate (s := A*s)
  have hF : Test F 1 := hH.comp (inflate_measurable _)
  obtain ⟨w,hw,hClose,hNorm⟩ := project (μ := Q) (u := near) (v := far)
    ((continuous_read (A := A) (s := s) s).measurable.comp measurable_fst)
    ((continuous_read (A := A) (s := s) (A*s)).measurable.comp measurable_fst)
    (continuous_report A s a).measurable hf hf₀ hfpos hg hgpos hF
  have hsqr := square_test hw
  have hmatch : error Q near far (report A s a) = matchingError A s π noise a := rfl
  rw [hmatch] at hClose hNorm
  change |(∫ ω, f (read s ω.1)*g (read (A*s) ω.1)*H (inflate (read (A*s) ω.1)) ∂Q) -
    (∫ ω, f (read s ω.1)*g (read (A*s) ω.1)*w (report A s a ω) ∂Q)| ≤ _ at hClose
  rw [integral_wall hA hHshell,integrate_noise hf hg hw,
    ← hpair H hHb (hHshell.mono (Finset.coe_subset.mpr (shell_window hA s))),
    ← hpair _ (average_bounded A s noise a hw) (average_support A s noise a w)] at hClose
  change (∫ ω, f₀ (read s ω.1)*g (read (A*s) ω.1)* (fun y => w y^2) (report A s a ω) ∂Q)
    ≤ (∫ ω, f₀ (read s ω.1)*g (read (A*s) ω.1)*
      (fun σ => H σ^2) (inflate (read (A*s) ω.1)) ∂Q) + _ at hNorm
  have hHb₂ : IsBoundedObservable (fun σ => H σ^2) := by
    simpa only [pow_two] using hHb.mul hHb
  rw [integrate_noise hf₀ hg hsqr,integral_wall hA hH₂,
    ← hlaw _ (average_bounded A s noise a hsqr) (average_support A s noise a _),
    ← hlaw _ hHb₂ (hH₂.mono (Finset.coe_subset.mpr (shell_window hA s)))] at hNorm
  refine ⟨w,hw,hClose,?_⟩
  refine (integral_mono ?_ ((average_bounded A s noise a hsqr).integrable ν) ?_).trans hNorm
  · have hb := average_bounded A s noise a hw
    simpa only [pow_two] using (hb.mul hb).integrable ν
  · intro σ
    exact mean_square (noiseLaw noise m) (hw.comp (measurable_id.add measurable_const))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Annulus
