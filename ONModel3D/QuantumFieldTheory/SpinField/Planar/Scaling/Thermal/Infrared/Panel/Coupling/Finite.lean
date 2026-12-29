module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Table

/-! Bounded finite white costs at a varying inverse temperature.
The spin marginal uses its own finite window density. The independent
noise entries retain their original likelihood increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Dual

open LayerBridge.Exterior (read continuous_read)

open Scaling.Equator.Window.Ramp.White
variable {ν : Channel.State} {β : ℝ}

private theorem hlog (ν : Channel.State) (U : Finset Site) (β : ℝ) :
    Integrable (fun σ => Real.log (windowDensity 2 U (β,ν) (read U σ))) ν.toMeasure :=
  (((windowDensity 2 U (β,ν)).continuous.comp (continuous_read U)).log
    (fun _ => (windowDensity_pos _ _ _).ne')).integrable_of_hasCompactSupport
      (.of_compactSpace _)

private theorem true_density (X : ℝ) (hν : IsFreeBoundaryState β ν) (U : Finset Site) :
    Dual.Density same base (White.law ν X) (truth U) (fun p => Real.log (windowDensity 2 U (β,ν) (read U p.1))) where
  meas := (((windowDensity 2 U (β,ν)).continuous.comp (continuous_read U)).measurable.comp measurable_fst).log
  use := by
    intro x y he
    have hm : read U x.1 = read U y.1 :=
      funext fun i => he (Sum.inl i.val) ((mem_truth _ _).mpr i.property)
    dsimp only
    rw [hm]
  finite := (spin_law X ν).integrable_comp_of_integrable (hlog ν U β)
  formula g hg hu := by
    obtain ⟨f, hf, rfl⟩ := truth_factor hg hu
    have hs : Measurable (fun σ : Channel.Field => f (read U σ)) :=
      hf.comp (continuous_read U).measurable
    have hm : Measurable (fun η => f η * windowDensity 2 U (β, ν) η) :=
      hf.mul (windowDensity 2 U _).continuous.measurable
    simp only [Real.exp_log (windowDensity_pos _ _ _)]
    exact (spin_integral X ν hs).trans
      ((integral_window (resamplesWindow_of_gibbs (free_isGibbs hν) U) hf).trans
        (base_integral hm).symm)

theorem finite (hν : IsFreeBoundaryState β ν) (X : ℝ) : Dual.Bounded same base (White.law ν X) := by
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∃ j : Tag, Sum.inr j ∈ A
    · obtain ⟨j, hj⟩ := h
      obtain ⟨b, hb⟩ := ih _ (erase_ssubset hj)
      refine ⟨b + ∫ p, entry X j p ∂White.law ν X, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have hg : Uses same (insert (Sum.inr j) (A.erase (Sum.inr j))) u.f := by
        rwa [insert_erase hj]
      apply (upper_increment ν X u hg (notMem_erase _ _)).trans
      exact add_le_add (hb ⟨_, (noiseReset j).uses (u := u) hg, rfl⟩) le_rfl
    · have ha : A ⊆ truth (sites A) := by
        rintro (i|j) hi
        · exact (mem_truth _ _).mpr (mem_image_of_mem (Sum.elim id Prod.fst) hi)
        · exact False.elim (h ⟨j, hi⟩)
      refine ⟨∫ p, Real.log (windowDensity 2 (sites A) (β,ν) (read (sites A) p.1)) ∂White.law ν X,?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact (true_density X hν (sites A)).bound u (hu.mono ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling
end
