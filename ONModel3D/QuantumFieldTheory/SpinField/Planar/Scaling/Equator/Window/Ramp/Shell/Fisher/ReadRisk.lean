module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Observed
import all ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint

/-! A refined posterior is sampled here by the actual angular
marginal. Its scalar risk has the same expectation if the new
angles are taken from the original sample. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory Finset StatisticalMechanics
open Budget.Trial Budget.Trial.Magnetic
open Stress.Fixed.Construction.Posterior.Precision (risk compact_bound)
open LayerBridge.Exterior (read continuous_read)
open NonGaussian (betaChi)

variable {U J P : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    {ν : Channel.State} (X : ℝ) {K : Type} [Fintype K]

theorem read_integral {f : Sample → ℝ} (hν : ResamplesWindow betaChi U ν)
    (hj : J ⊆ U) (hp : P ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hf : Measurable f) (ho : On (J ∪ P) D A f) (hi : Integrable f (Magnetic.law ν X A)) :
    Integrable (fun p => ∫ e, f (fill P (p,e)) ∂Magnetic.reading ν X U J D A p P)
      (Magnetic.law ν X A) ∧
      (∫ p, ∫ e, f (fill P (p,e)) ∂Magnetic.reading ν X U J D A p P
        ∂Magnetic.law ν X A) = ∫ p, f p ∂Magnetic.law ν X A := by
  have hU : On U D A f :=
    fun p q hs => ho p q (fun i hi => hs i (union_subset hj hp hi))
  have he (p : Sample) : (∫ e, f (fill P (p,e)) ∂Magnetic.reading ν X U J D A p P) =
      ∫ σ, f (replaceState (p,σ)) ∂(state ν X U J D A p).toMeasure := by
    have hm : Measurable (fun e => f (fill P (p,e))) :=
      hf.comp ((measurable_fill P).comp measurable_prodMk_left)
    have hw : Measurable (fun σ => f (replaceState (p,σ))) :=
      hf.comp (measurable_replaceState.comp measurable_prodMk_left)
    have ht : Measurable (fun σ : Channel.Field => f (fill P (p,read P σ))) :=
      hm.comp (continuous_read P).measurable
    rw [Magnetic.reading, integral_map (continuous_read P).measurable.aemeasurable
      hm.aestronglyMeasurable]
    change (∫ σ, f (fill P (p,read P σ)) ∂(state ν X U J D A p).toMeasure) = _
    rw [integral_state _ _ _ _ _ _ _ ht,integral_state _ _ _ _ _ _ _ hw]
    refine integral_congr_ae (ae_of_all _ fun η =>
      congrArg (Magnetic.posterior ν X U J D A p η * ·) ?_)
    refine ho _ _ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    intro i hi
    by_cases h : i ∈ P
    · simp [fill,White.fill,fillRegion,LayerBridge.Exterior.read,replaceState,h]
    have hj' := (mem_union.mp hi).resolve_right h
    simp [fill,White.fill,fillRegion,replaceState,h,hj']
  simp_rw [he]
  exact sample_integral X hν hj hd ha hf hU hi

theorem more_integral (hν : ResamplesWindow betaChi U ν)
    (hj : J ⊆ U) (hp : P ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    {Y : K → Channel.Field → ℝ} (hy : ∀ j, Continuous (Y j))
    (hl : ∀ j, DependsOn (Y j) (U : Set Site)) (u v : K → ℝ) (t : ℝ) (i : K) :
    Integrable (fun p => more ν X U J P D A Y u v p t i) (Magnetic.law ν X A) ∧
    (∫ p, more ν X U J P D A Y u v p t i ∂Magnetic.law ν X A) =
      (∫ p, risk (state ν X U J D A p) (curve Y u v t) (Y i) ∂Magnetic.law ν X A) -
      (∫ p, risk (state ν X U (J ∪ P) D A p) (curve Y u v t) (Y i)
        ∂Magnetic.law ν X A) := by
  let F := fun J p => risk (state ν X U J D A p) (curve Y u v t) (Y i)
  have hs (j : K) : Continuous (curve Y u v t j) := continuous_const.mul (hy j)
  have hu (j : K) : DependsOn (curve Y u v t j) (U : Set Site) :=
    fun _ _ h => congrArg (_ * ·) (hl j h)
  have hm (J : Finset Site) : Measurable (F J) :=
    measurable_risk (state ν X U J D A) (state_measurable ..)
      (W := fun _ => curve Y u v t)
      (fun j => (hs j).measurable.comp measurable_snd) (hy i).measurable
  have hi (J : Finset Site) : Integrable (F J) (Magnetic.law ν X A) := by
    obtain ⟨B,hB⟩ := compact_bound (hy i)
    exact Integrable.of_bound (hm J).aestronglyMeasurable (2*(B*B))
      (ae_of_all _ fun _ => risk_bound _ hB hs)
  have ho := risk_on ν X (J ∪ P) hd ha (fun j => (hs j).measurable) hu
    (hy i).measurable (hl i)
  obtain ⟨h₁,h₂⟩ := read_integral X hν hj hp hd ha (hm _) ho (hi _)
  simp_rw [more_risk ν X J hp D A hy]
  exact ⟨(hi J).sub h₁, (integral_sub (hi J) h₁).trans
    (congrArg ((∫ p, F J p ∂Magnetic.law ν X A) - ·) h₂)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
