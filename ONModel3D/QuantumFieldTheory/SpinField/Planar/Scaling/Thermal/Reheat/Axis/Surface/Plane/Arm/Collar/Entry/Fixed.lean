module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.CompactDigit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.RingCode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Map
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Pair

/-! For each fixed free Gibbs law and observation window, a single
digit resolution controls all bounded tests of the opposite record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry

open Finset Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator
open Recovery.Relay.Label
open Prior (flat)
open Prior.Volume (width)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)

local notation "Ω" => SpinConfiguration 2
local notation "Word" => UniqueCFT.Entropy.Pattern

variable {β : ℝ} {ν : ProbabilityMeasure Ω} {A : Finset Site} {Z : Finset UniqueCFT.Entropy.Sweep.Site}

theorem fixed_ring_conditioning (hν : IsFreeBoundaryState β ν) (hD : Disjoint A (flat Z))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      ∀ {K I : Type*} [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
        [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I],
      ∀ {a : Word (Equator.Plane.block k Z) → Pattern 2 A → K} {g : Pattern 2 A → I}
        {F : I → Pattern 2 A × Pattern 2 (flat Z) → ℝ},
      (∀ j, Measurable (a j)) → Measurable g → Nonempty I →
      (∀ i, Measurable (F i)) → (∀ i q, 0 ≤ F i q ∧ F i q ≤ 1) →
      let s (σ : Ω) := (read A σ,read (flat Z) σ)
      let b (σ : Ω) := a (Prior.Volume.cell k Z σ) (read A σ)
      let L := MeasurableSpace.comap (fun σ : Ω => (b σ,read (flat Z) σ)) inferInstance
      let L' := MeasurableSpace.comap (fun σ : Ω => (b σ,Prior.Volume.cell k Z σ)) inferInstance
      letI : MeasurableSpace Ω := MeasurableSpace.pi
      |(∫ σ, centered (m := MeasurableSpace.pi) ν.toMeasure L' (F (g ((s σ).1)) ∘ s) σ ∂ν.toMeasure) -
        ∫ σ, centered (m := MeasurableSpace.pi) ν.toMeasure L (F (g ((s σ).1)) ∘ s) σ ∂ν.toMeasure| ≤ ε := by
  let ρ := ν.toMeasure.map (read A)
  let η := ν.toMeasure.map (read (flat Z))
  let s (σ : Ω) := (read A σ,read (flat Z) σ)
  let ν' := Recovery.Layer.pair ν A (flat Z)
  have hρ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (continuous_read _).measurable.aemeasurable).mpr inferInstance
  have hη : IsProbabilityMeasure η :=
    (Measure.isProbabilityMeasure_map_iff (continuous_read _).measurable.aemeasurable).mpr inferInstance
  have hs : MeasurePreserving s ν.toMeasure ν' :=
    ⟨(continuous_read A).measurable.prodMk (continuous_read (flat Z)).measurable,rfl⟩
  have hν' : IsProbabilityMeasure ν' :=
    (Measure.isProbabilityMeasure_map_iff hs.measurable.aemeasurable).mpr inferInstance
  have hLaw : ν' = (ρ.prod η).withDensity (fun q => ENNReal.ofReal (Pair.ratio β ν hD q)) := by
    change Recovery.Layer.pair ν A (flat Z) =
      ((ν.toMeasure.map (read A)).prod (ν.toMeasure.map (read (flat Z)))).withDensity
        (fun q => ENNReal.ofReal (Pair.ratio β ν hD q))
    rw [← Recovery.Layer.pair_fst ν A (flat Z),← Recovery.Layer.pair_snd ν A (flat Z)]
    exact Pair.likelihood β hν hD
  have hp (q) : 0 ≤ Pair.ratio β ν hD q :=
    Pair.ratio_nonneg β ν hD q
  have hNonempty : Nonempty (Pattern 2 (flat Z)) := nonempty_of_isProbabilityMeasure η
  obtain ⟨δ,hδ,hDigit⟩ := fine_digit_conditioning (ρ := ρ) (η := η)
    (Pair.continuous_ratio β ν hD) hp hε
  filter_upwards [ringCode_width.eventually_lt_const hδ] with k hk
  intro K I _ _ _ _ _ _ a g F ha hg hI hF hFb
  let c := ringCode k Z
  let L := MeasurableSpace.comap
    (fun q : Pattern 2 A × Pattern 2 (flat Z) => (a (c q.2) q.1,q.2)) inferInstance
  let L' := MeasurableSpace.comap
    (fun q : Pattern 2 A × Pattern 2 (flat Z) => (a (c q.2) q.1,c q.2)) inferInstance
  let _ : MeasurableSpace (Pattern 2 A × Pattern 2 (flat Z)) := Prod.instMeasurableSpace
  have hC : Measurable (fun q : Pattern 2 A × Pattern 2 (flat Z) => c q.2) :=
    (ringCode_measurable k Z).comp measurable_snd
  have hA : Measurable (fun q : Pattern 2 A × Pattern 2 (flat Z) => a (c q.2) q.1) :=
    (measurable_from_prod_countable_left (f := fun q : Pattern 2 A × Word (Equator.Plane.block k Z) =>
      a q.2 q.1) ha).comp (measurable_fst.prodMk hC)
  have hL : L ≤ Prod.instMeasurableSpace := (hA.prodMk measurable_snd).comap_le
  have hL' : L' ≤ Prod.instMeasurableSpace := (hA.prodMk hC).comap_le
  have h := hDigit (c := c) (F := F) (ringCode_measurable k Z)
    (fun _ _ he => (ringCode_diameter he).trans_lt hk) ha hg hI hF hFb
  rw [← hLaw] at h
  change |(∫ y, centered (m := Prod.instMeasurableSpace) ν' L' (F ((g ∘ Prod.fst) y)) y ∂ν') -
    ∫ y, centered (m := Prod.instMeasurableSpace) ν' L (F ((g ∘ Prod.fst) y)) y ∂ν'| ≤ ε at h
  have hmap := selected_centered_map hs hL (hg.comp measurable_fst) hF hFb
  have hmap' := selected_centered_map hs hL' (hg.comp measurable_fst) hF hFb
  rw [← hmap,← hmap'] at h
  simpa only [L,L',s,c,MeasurableSpace.comap_comp,Function.comp_def,ringCode_read] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry
