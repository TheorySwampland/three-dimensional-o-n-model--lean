module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Record.Filtration
import Mathlib.Probability.Martingale.Convergence

/-! # Magnetic records on an arbitrary coupling

The test may depend on random variables in addition to the field.
Increasing the length of its magnetic record recovers conditioning
on every compact reading of the region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint

open Critical Filter MeasureTheory QFTInfra.Foundation
open Strong.Magnetic (info info_le)
open Strong.Record (filtration information)
open scoped Topology

variable {Ξ : Type*} [m : MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {G : Ξ → Field 2} {μ : FieldLaw 2} {D : Set (Point 2)} {b : ℕ → Cut} {Y : Ξ → ℝ}

theorem conditional (hp : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (hb : Generates D μ b) (hY : Integrable Y ρ) :
    ρ[Y | MeasurableSpace.comap G (MeasurableSpace.comap (bits b) inferInstance)]
      =ᵐ[ρ] ρ[Y | MeasurableSpace.comap G (info D)] := by
  have hD : MeasurableSpace.comap G (info D) ≤ m :=
    (MeasurableSpace.comap_mono (info_le D)).trans hp.comap_le
  have hB := MeasurableSpace.comap_mono (g := G) (Magnetic.bits_le hb)
  refine ae_eq_condExp_of_forall_setIntegral_eq hD hY
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    (stronglyMeasurable_condExp.mono hB).aestronglyMeasurable
  rintro _ ⟨s,hs,rfl⟩ _
  obtain ⟨t,ht,he⟩ := Magnetic.info_le_bits hb _ hs
  rw [← hg] at he
  have hs' : G ⁻¹' s =ᵐ[ρ] G ⁻¹' t := ae_of_ae_map hp.aemeasurable he
  rw [setIntegral_congr_set hs',setIntegral_congr_set (f := Y) hs']
  exact setIntegral_condExp (hB.trans hD) hY ⟨t,ht,rfl⟩

theorem increasing (hp : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (hb : Generates D μ b) (hY : Integrable Y ρ) :
    ∀ᵐ ξ ∂ρ, Tendsto
      (fun j => (ρ[Y | MeasurableSpace.comap (Cell.read b j ∘ G) inferInstance]) ξ)
        atTop (𝓝 ((ρ[Y | MeasurableSpace.comap G (info D)]) ξ)) := by
  let ℱ : Filtration ℕ m :=
    ⟨fun j => MeasurableSpace.comap G (filtration b j),
      fun _ _ h => MeasurableSpace.comap_mono ((filtration b).mono h),
      fun j => (MeasurableSpace.comap_mono ((filtration b).le j)).trans hp.comap_le⟩
  have he : (⨆ j, ℱ j) =
      MeasurableSpace.comap G (MeasurableSpace.comap (bits b) inferInstance) := by
    rw [← information,MeasurableSpace.comap_iSup]
  have hl := tendsto_ae_condExp (μ := ρ) (ℱ := ℱ) Y
  rw [he] at hl
  filter_upwards [hl,conditional hp hg hb hY] with ξ hξ hξ'
  rw [← hξ']
  have hj (j : ℕ) : ℱ j = MeasurableSpace.comap (Cell.read b j ∘ G) inferInstance :=
    MeasurableSpace.comap_comp
  simp_rw [hj] at hξ
  exact hξ

theorem converge (hp : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (hb : Generates D μ b) (hy : Measurable Y) (hY : ∀ ξ, Y ξ ∈ Set.Icc (0:ℝ) 1) :
    ∀ᵐ ξ ∂ρ, Tendsto
      (fun j => (ρ[Y | MeasurableSpace.comap (Cell.read b j ∘ G) inferInstance]) ξ)
        atTop (𝓝 ((ρ[Y | MeasurableSpace.comap G (info D)]) ξ)) :=
  increasing hp hg hb (Integrable.of_bound hy.aestronglyMeasurable 1
    (.of_forall fun ξ => (Real.norm_of_nonneg (hY ξ).1).trans_le (hY ξ).2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint
end
