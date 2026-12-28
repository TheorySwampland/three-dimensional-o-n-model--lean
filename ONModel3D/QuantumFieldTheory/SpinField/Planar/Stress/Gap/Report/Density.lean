module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Trim
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import ONModel3D.StatisticalMechanics.GibbsLimit

/-!
# The weight of the full exterior on the far annular shell

Compare the full and finite-volume marginals on the shell itself.
A single Gibbs update then extends the identity to every interior
test. Only an upper bound on this density is needed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open scoped Topology InnerProductSpace

variable {I Ω Λ : Finset Site} {X : Observable}

open Construction

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)} {s : ℕ} {D : ℝ}

def ratio (ν μ : ProbabilityMeasure (SpinConfiguration 2)) (Λ : Finset Site) : Observable :=
  fun σ => windowDensity 2 Λ (betaChi, ν) (Λ.restrict σ) /
    windowDensity 2 Λ (betaChi, μ) (Λ.restrict σ)

theorem ratio_pos (ν μ : ProbabilityMeasure (SpinConfiguration 2)) (Λ : Finset Site)
    (σ : SpinConfiguration 2) : 0 < ratio ν μ Λ σ :=
  div_pos (windowDensity_pos ..) (windowDensity_pos ..)

theorem ratio_continuous (ν μ : ProbabilityMeasure (SpinConfiguration 2)) (Λ : Finset Site) :
    Continuous (ratio ν μ Λ) := by
  have h : Continuous (Λ.restrict (π := fun _ => Spin 2)) :=
    continuous_pi fun _ => continuous_apply _
  exact ((windowDensity 2 Λ (betaChi, ν)).continuous.comp h).div
    ((windowDensity 2 Λ (betaChi, μ)).continuous.comp h) fun _ => (windowDensity_pos ..).ne'

theorem ratio_support (ν μ : ProbabilityMeasure (SpinConfiguration 2)) (Λ : Finset Site) :
    DependsOn (ratio ν μ Λ) (Λ : Set Site) := by
  intro σ τ hστ
  have h : Λ.restrict σ = Λ.restrict τ := funext fun i => hστ i.val i.property
  rw [ratio, ratio, h]

theorem integral_ratio (hν : ResamplesWindow betaChi Λ ν) (hμ : ResamplesWindow betaChi Λ μ)
    (hX : Measurable X) (hx : DependsOn X (Λ : Set Site)) :
    (∫ σ, X σ ∂ν.toMeasure) = ∫ σ, X σ * ratio ν μ Λ σ ∂μ.toMeasure := by
  let F := fun η : Pattern 2 Λ => X (fillRegion Λ (exterior 0) η)
  let G := fun η : Pattern 2 Λ => windowDensity 2 Λ (betaChi, ν) η /
    windowDensity 2 Λ (betaChi, μ) η
  have hF : Measurable F := hX.comp (continuous_fill _ _).measurable
  have hG : Measurable G := (windowDensity 2 Λ (betaChi, ν)).continuous.measurable.div
    (windowDensity 2 Λ (betaChi, μ)).continuous.measurable
  have he (σ : SpinConfiguration 2) : X σ = F (Λ.restrict σ) := by
    exact hx fun i hi => by simp [fillRegion, show i ∈ Λ from hi]
  simp_rw [he]
  refine (integral_window hν hF).trans (Eq.trans ?_
    (integral_window hμ (F := fun η => F η * G η) (hF.mul hG)).symm)
  refine integral_congr_ae (.of_forall fun η => ?_)
  dsimp only [G]
  rw [mul_assoc, div_mul_cancel₀ _ (windowDensity_pos ..).ne']

theorem shell_interior (hs : 0 < s) : neighborhood (shell s) ⊆ box (4 * s) := by
  have hd : shell s ⊆ box (2 * s) := Finset.sdiff_subset
  have hn : neighborhood (shell s) ⊆ neighborhood (box (2 * s)) :=
    Finset.union_subset_union hd (Finset.union_subset_union
      (Finset.image_mono _ (incident_mono hd)) (Finset.image_mono _ (incident_mono hd)))
  exact hn.trans ((Activation.neighborhood_box _).trans (Cut.box_subset (by omega)))

theorem integral_outer (hν : IsFreeBoundaryState betaChi ν) (hs : 0 < s)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box (2 * s) : Set Site)) :
    (∫ σ, X σ ∂ν.toMeasure) =
      ∫ σ, X σ * ratio ν (freeCube s) (shell s) σ ∂(freeCube s).toMeasure := by
  have hg := free_isGibbs hν
  have hy : DependsOn (gibbsAverage (box s) X) (shell s : Set Site) := by
    refine (gibbsAverage_dependsOn hX.1 hx _).mono (Finset.coe_subset.mpr
      (Finset.sdiff_subset_sdiff (Finset.union_subset (Finset.Subset.refl _) ?_)
        (Finset.Subset.refl _)))
    exact (Activation.neighborhood_box _).trans (Cut.box_subset (by omega))
  have hr := ratio_support ν (freeCube s) (shell s)
  have hh : IsBoundedObservable (ratio ν (freeCube s) (shell s)) :=
    .of_continuous (ratio_continuous ..)
  have he := integral_free_update (freeCube_interior hs le_rfl) hX hh
    (hr.mono fun _ hm => (Finset.mem_sdiff.mp hm).2)
  refine ((LayerBridge.Surface.inRegion_of_gibbs hg _ _ (Finset.Subset.refl (box s))).integral
    (hX.integrable ν)).trans ?_
  exact (integral_ratio (resamplesWindow_of_gibbs hg (shell s))
    (free_updates (shell_interior hs)).window (hX.gibbsAverage _).1 hy).trans he.symm

/-- Domination is needed on the observed shell only. -/
def OuterBound (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (D : ℝ) : Prop :=
  ∀ X : Observable, IsBoundedObservable X → DependsOn X (shell s : Set Site) →
    (∫ σ, |X σ| ∂ν.toMeasure) ≤ D * ∫ σ, |X σ| ∂(freeCube s).toMeasure

theorem OuterBound.weight (hb : OuterBound ν s D)
    (hν : IsFreeBoundaryState betaChi ν) (hs : 0 < s) (hd : 0 ≤ D) :
    ∃ G : Observable, IsBoundedObservable G ∧ DependsOn G (shell s : Set Site) ∧
      (∀ σ, 0 ≤ G σ) ∧ (∀ σ, |G σ| ≤ D) ∧
      ∀ X, IsBoundedObservable X → DependsOn X (box (2 * s) : Set Site) →
        (∫ σ, X σ ∂ν.toMeasure) = ∫ σ, X σ * G σ ∂(freeCube s).toMeasure := by
  let g := ratio ν (freeCube s) (shell s)
  have hg : IsBoundedObservable g := .of_continuous (ratio_continuous ..)
  have hs' := ratio_support ν (freeCube s) (shell s)
  have he : trim g D =ᵐ[(freeCube s).toMeasure] g := by
    refine trim_ae hg hs' fun X hX hx => ?_
    have hw := integral_outer hν hs hX (hx.mono (Finset.coe_subset.mpr Finset.sdiff_subset))
    simp_rw [mul_comm (g _)]
    rw [← hw]
    exact abs_integral_le_integral_abs.trans (hb X hX hx)
  refine ⟨trim g D, trim_bounded hg hd, trim_support hs' _,
    trim_nonneg (fun σ => (ratio_pos _ _ _ σ).le) _, trim_le g hd, fun X hX hx => ?_⟩
  exact (integral_outer hν hs hX hx).trans (integral_congr_ae
    (he.mono fun σ hσ => congrArg (X σ * ·) hσ.symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
