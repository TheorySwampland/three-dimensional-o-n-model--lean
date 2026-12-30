module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Orthogonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fisher.Risk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Reread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Sample
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Reference
import Mathlib.Tactic.Ring

/-! Resampling with extra pins fixes both conditional means, in every
row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Fisher

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell Scaling.Equator.Window.Ramp.Shell.Fisher

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Budget.Trial Budget.Trial.Magnetic
open Stress.Fixed.Construction.Posterior.Precision (square_shift)

variable {U J V : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    {ν : Channel.State} (X : ℝ) {f : Channel.Field → ℝ}

theorem resampled_square (hν : ResamplesWindow β U ν)
    (hj : J ⊆ V) (hv : V ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hf : Continuous f) (hl : DependsOn f (U : Set Site)) :
    let F := fun p => ∫ σ, f σ ∂(Budget.Trial.Magnetic.state β ν X U J D A p).toMeasure
    Integrable (fun p => ∫ σ, (f σ - F p)^2 ∂(Budget.Trial.Magnetic.state β ν X U V D A p).toMeasure)
      (Magnetic.law ν X A) ∧
      (∫ p, ∫ σ, (f σ - F p)^2 ∂(Budget.Trial.Magnetic.state β ν X U V D A p).toMeasure ∂Magnetic.law ν X A) =
        ∫ p, (f p.1.1 - F p)^2 ∂Magnetic.law ν X A := by
  intro F
  let k := fun p : Sample => (f p.1.1 - F p)^2
  have hm : Measurable k := Budget.Plan.Fisher.measurable_error ν X U J D A hf.measurable
  have ho : On U D A k := Budget.Plan.Fisher.error_on ν X J (hj.trans hv) hd ha hf.measurable hl
  have he (p : Sample) :
      (∫ σ, (f σ - F p)^2 ∂(Budget.Trial.Magnetic.state β ν X U V D A p).toMeasure) =
        ∫ σ, k (replaceState (p,σ)) ∂(Budget.Trial.Magnetic.state β ν X U V D A p).toMeasure := by
    have h₁ : Measurable fun σ => (f σ - F p)^2 := (hf.measurable.sub measurable_const).pow_const _
    have h₂ : Measurable fun σ => k (replaceState (p,σ)) :=
      hm.comp (measurable_replaceState.comp measurable_prodMk_left)
    rw [Budget.Trial.Magnetic.integral_state _ _ _ _ _ _ _ h₁,Budget.Trial.Magnetic.integral_state _ _ _ _ _ _ _ h₂]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    have hF : F (replaceState (p,fillRegion (U \ V) p.1.1 η)) = F p :=
      Budget.Plan.Fisher.mean_on ν X J hd ha hf.measurable hl _ _
        (fun i hi => replace_spins U V p η i (hj hi)) (fun _ _ => rfl) (fun _ _ => rfl)
    simp only [k,hF]
    rfl
  simp_rw [he]
  exact sample_integral X hν hv hd ha hm ho (Budget.Plan.Fisher.integrable_error ν X U J D A hf)

theorem error_drop (hν : ResamplesWindow β U ν)
    (hj : J ⊆ V) (hv : V ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hf : Continuous f) (hl : DependsOn f (U : Set Site)) :
    let F := fun J p => ∫ σ, f σ ∂(Budget.Trial.Magnetic.state β ν X U J D A p).toMeasure
    (∫ p, (f p.1.1 - F J p)^2 ∂Magnetic.law ν X A) -
      (∫ p, (f p.1.1 - F V p)^2 ∂Magnetic.law ν X A) =
      ∫ p, (F V p - F J p)^2 ∂Magnetic.law ν X A := by
  intro F
  obtain ⟨h₁,e₁⟩ := resampled_square X hν hj hv hd ha hf hl
  obtain ⟨h₂,e₂⟩ := resampled_square X hν (Subset.refl V) hv hd ha hf hl
  dsimp only at e₁ e₂
  unfold F
  rw [← e₁,← e₂,← integral_sub h₁ h₂]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have hi := hf.integrable_of_hasCompactSupport (μ := (Budget.Trial.Magnetic.state β ν X U V D A p).toMeasure)
    (.of_compactSpace _)
  have hs := (hf.pow 2).integrable_of_hasCompactSupport (μ := (Budget.Trial.Magnetic.state β ν X U V D A p).toMeasure)
    (.of_compactSpace _)
  simp only [square_shift hi hs]
  ring

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Budget.Trial Budget.Trial.Magnetic

variable {U J P : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    {ν : Channel.State} (X : ℝ) (Y : Panel)

theorem more_density_disjoint (hν : ResamplesWindow β U ν)
    (hj : J ⊆ U) (hp : P ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hy : Y.support ⊆ U) (he : Disjoint D Y.read.toRight)
    {Z : (↥Y.support × Fin 2) → Channel.Field → ℝ} (hz : ∀ j, Continuous (Z j))
    (hl : ∀ j, DependsOn (Z j) (U : Set Site)) (u v : (↥Y.support × Fin 2) → ℝ) (t : ℝ)
    (ht : curve Z u v t = Budget.Plan.Fisher.input X Y) (i : ↥Y.support × Fin 2) :
    let F := fun J p => ∫ σ, Z i σ ∂(Budget.Trial.Magnetic.state β ν X U J (D ∪ Y.read.toRight) A p).toMeasure
    (∫ p, more β ν X U J P D A Z u v p t i ∂Magnetic.law ν X A) =
      ∫ p, (F (J ∪ P) p - F J p)^2 ∂Magnetic.law ν X A := by
  intro F
  have hv := union_subset hj hp
  have hd' (j) (hh : j ∈ D ∪ Y.read.toRight) : j.1 ∈ U :=
    (mem_union.mp hh).elim (hd j) fun h => hy (Budget.Plan.Fisher.site_mem h)
  have hg := (more_integral X hν hj hp hd ha hz hl u v t i).2
  rw [ht,Budget.Plan.Fisher.risk_eq_disjoint X Y hν hj hd ha hy he (hz i) (hl i),
    Budget.Plan.Fisher.risk_eq_disjoint X Y hν hv hd ha hy he (hz i) (hl i)] at hg
  exact hg.trans (error_drop X hν subset_union_left hv hd' ha (hz i) (hl i))

theorem more_density (hν : ResamplesWindow β U ν)
    (hj : J ⊆ U) (hp : P ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hy : Y.support ⊆ U) (he : ∀ j ∈ D, j.1 ∉ Y.support)
    {Z : (↥Y.support × Fin 2) → Channel.Field → ℝ} (hz : ∀ j, Continuous (Z j))
    (hl : ∀ j, DependsOn (Z j) (U : Set Site)) (u v : (↥Y.support × Fin 2) → ℝ) (t : ℝ)
    (ht : curve Z u v t = Budget.Plan.Fisher.input X Y) (i : ↥Y.support × Fin 2) :
    let F := fun J p => ∫ σ, Z i σ ∂(Budget.Trial.Magnetic.state β ν X U J (D ∪ Y.read.toRight) A p).toMeasure
    (∫ p, more β ν X U J P D A Z u v p t i ∂Magnetic.law ν X A) =
      ∫ p, (F (J ∪ P) p - F J p)^2 ∂Magnetic.law ν X A := by
  exact more_density_disjoint X Y hν hj hp hd ha hy
    (disjoint_left.mpr fun j hj hy' => he j hj (Budget.Plan.Fisher.site_mem hy')) hz hl u v t ht i

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Fisher
end
