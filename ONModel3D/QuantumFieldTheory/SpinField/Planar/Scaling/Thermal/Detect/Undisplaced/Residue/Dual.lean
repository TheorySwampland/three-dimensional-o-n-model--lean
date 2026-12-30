module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Dual.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Dual.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Weight

/-! Readings of the true spins and of the dual table carry the same information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse.Register

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Pulse
open Stress.Fixed.Construction.Mesh.Root.Pulse.Register

section

variable {β : ℝ}

open MeasureTheory InformationTheory ProbabilityTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Critical NonGaussian Scaling.Equator.Window.Ramp
open scoped ENNReal Classical

variable {Ω : Type} [MeasurableSpace Ω]

variable {J U : Finset Site} {D : Finset White.Tag} (q : Readout J D Ω)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (X : ℝ)

theorem Readout.density (hν : ResamplesWindow β U ν) (hJ : J ⊆ U)
    (hD : ∀ j ∈ D, j.1 ∈ U) :
    (White.law ν X).map q.take =
      (White.base.map q.take).withDensity
        (fun z => ENNReal.ofReal (Window.Ramp.White.density β ν X U J D (q.put z))) := by
  have hm : Measurable fun z => ENNReal.ofReal (Window.Ramp.White.density β ν X U J D (q.put z)) :=
    ((Window.Ramp.White.measurable_density ν X U J D).comp q.restored).ennreal_ofReal
  ext s hs
  rw [Measure.map_apply q.measured hs,withDensity_apply _ hs,
    ← lintegral_indicator hs,lintegral_map (hm.indicator hs) q.measured,
    ← lintegral_indicator_one (q.measured hs)]
  have hu : White.On J D ((q.take ⁻¹' s).indicator fun _ => (1 : ℝ≥0∞)) := by
    intro p p' ht hn
    simp only [Set.indicator,Set.mem_preimage,q.on p p' ht hn]
  refine (Window.Ramp.White.observed X hν hJ hD (measurable_const.indicator (q.measured hs)) hu).trans ?_
  refine lintegral_congr fun p => ?_
  have hf := Window.Ramp.White.density_on (β := β) ν X J hD (q.put (q.take p)) p (q.spin p) (q.noise p)
  by_cases h : q.take p ∈ s <;> simp [Set.indicator,h,hf]

theorem Readout.kl (hν : ResamplesWindow β U ν) (hJ : J ⊆ U)
    (hD : ∀ j ∈ D, j.1 ∈ U) :
    klDiv ((White.law ν X).map q.take) (White.base.map q.take) =
      ENNReal.ofReal (Dual.cost White.same White.base (White.law ν X) (White.labels J D)) := by
  let f z := Window.Ramp.White.density β ν X U J D (q.put z)
  have hp : IsProbabilityMeasure ((White.law ν X).map q.take) :=
    (Measure.isProbabilityMeasure_map_iff q.measured.aemeasurable).mpr inferInstance
  have hq : IsProbabilityMeasure (White.base.map q.take) :=
    (Measure.isProbabilityMeasure_map_iff q.measured.aemeasurable).mpr inferInstance
  have h₁ : MeasurePreserving q.take (White.law ν X) ((White.law ν X).map q.take) :=
    ⟨q.measured,rfl⟩
  have h₂ : White.base.map q.take =
      (White.base.map q.take).withDensity (fun _ => ENNReal.ofReal 1) := by simp
  have h₃ (p) : f (q.take p) / 1 = Window.Ramp.White.density β ν X U J D p :=
    (div_one _).trans (Window.Ramp.White.density_on ν X J hD _ _ (q.spin p) (q.noise p))
  have h₄ : Integrable (fun p => Real.log (f (q.take p) / 1)) (White.law ν X) := by
    simp only [h₃]
    exact Window.Ramp.White.log_integrable ..
  have he := Posterior.Precision.klDiv_ratio
    (f := f) (g := fun _ => 1)
    ((Window.Ramp.White.measurable_density ν X U J D).comp q.restored) measurable_const
    (fun _ => Window.Ramp.White.density_pos ..) (fun _ => one_pos) ((Readout.density q) X hν hJ hD) h₂ h₁ h₄
  rw [Window.Ramp.White.cost_eq X hν hJ hD,he]
  simp only [h₃]

theorem cost_nonneg (hν : ResamplesWindow β U ν) (hJ : J ⊆ U)
    (hD : ∀ j ∈ D, j.1 ∈ U) :
    0 ≤ Dual.cost White.same White.base (White.law ν X) (White.labels J D) := by
  rw [Window.Ramp.White.cost_eq X hν hJ hD]
  have h := (Window.Ramp.White.law_density X hν hJ hD).bound (Dual.Test.zero _) (fun _ _ _ => rfl)
  simpa [Dual.Test.value,Dual.Test.zero,Dual.Test.logMean] using h

end

section

variable {β : ℝ}

open MeasureTheory InformationTheory ProbabilityTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Critical NonGaussian Scaling.Equator.Window.Ramp
open scoped ENNReal Classical

open UniqueCFT.Entropy

local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {S U V F : Finset Site} {D : Finset White.Tag} {μ : Grid.Law} (X : ℝ)

private theorem four_records (q : Readout S D Ω)
    (hμ : ResamplesWindow β F μ) (hS : S ⊆ F) (hU : U ⊆ F) (hV : V ⊆ F)
    (hD : ∀ j ∈ D, j.1 ∈ F)
    (hsu : Disjoint S U) (hsv : Disjoint S V) (huv : Disjoint U V) :
    let p := White.law μ X
    let cost := fun J => Dual.cost White.same White.base p (White.labels J D)
    ENNReal.ofReal (cost (S ∪ V ∪ U)) + ENNReal.ofReal (cost S) =
      ENNReal.ofReal (cost (S ∪ V)) + ENNReal.ofReal (cost (S ∪ U)) +
      excess (p.map ((q.add V).add U).take) measurable_fst := by
  let p := White.law μ X
  let M := p.map ((q.add V).add U).take
  let ρ := White.base.map q.take
  have hρ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff q.measured.aemeasurable).mpr inferInstance
  have hf : M.fst = p.map (q.add V).take :=
    Measure.map_map (μ := p) measurable_fst ((q.add V).add U).measured
  have hf' : (p.map (q.add V).take).fst = p.map q.take :=
    Measure.map_map (μ := p) measurable_fst (q.add V).measured
  have hg : M.map (Prod.map Prod.fst id) = p.map (q.add U).take :=
    Measure.map_map (μ := p) (measurable_fst.prodMap measurable_id) ((q.add V).add U).measured
  have ht : Disjoint (S ∪ V) U := Finset.disjoint_union_left.mpr ⟨hsu,huv.symm⟩
  have h₀ := four M ρ (reference 2 V) (reference 2 U)
  have hv := Finset.union_subset hS hV
  have hu := Finset.union_subset hS hU
  rw [hf,hf',hg] at h₀
  have h₁ := (Readout.kl ((q.add V).add U)) X hμ (Finset.union_subset hv hU) hD
  have h₂ := (Readout.kl (q.add V)) X hμ hv hD
  have h₃ := (Readout.kl (q.add U)) X hμ hu hD
  rw [(q.add V).independent ht,q.independent hsv] at h₁
  rw [q.independent hsv] at h₂
  rw [q.independent hsu] at h₃
  dsimp only
  rw [← h₁, ← (Readout.kl q) X hμ hS hD, ← h₂, ← h₃]
  exact h₀

variable {Y : Panel}

local instance table_standard {I : Type} [Fintype I] : StandardBorelSpace (I × Fin 2 → ℝ) := by
  have : Countable (I × Fin 2) := inferInstance
  exact StandardBorelSpace.pi_countable

theorem trueInfo_eq (hμ : ResamplesWindow β F μ)
    (hS : S ⊆ F) (hU : U ⊆ F) (hV : V ⊆ F) (hY : Y.support ⊆ F)
    (hsu : Disjoint S U) (hsv : Disjoint S V) (huv : Disjoint U V) :
    trueInfo μ S U V (signal Y X) =
      ENNReal.ofReal (cmi (White.H μ X) (truth U) (truth S ∪ Y.read) (truth V)) := by
  have hD : ∀ j ∈ entries Y, j.1 ∈ F := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact hY hi
  have hs := four_records X (common Y S) hμ hS hU hV hD hsu hsv huv
  dsimp only at hs
  rw [cost_formula,trueInfo]
  refine recover (cost_nonneg X hμ (Finset.union_subset (Finset.union_subset hS hV) hU) hD)
    (cost_nonneg X hμ hS hD) (cost_nonneg X hμ (Finset.union_subset hS hV) hD)
    (cost_nonneg X hμ (Finset.union_subset hS hU) hD) ?_
  exact hs.trans (congrArg (_ + ·) (excess_congr measurable_fst (full Y S U V μ X)))

theorem trueInfo_exact (hμ : ResamplesWindow β F μ)
    (hS : S ⊆ F) (hU : U ⊆ F) (hV : V ⊆ F) (hY : Y.support ⊆ F)
    (huv : Disjoint U V) :
    trueInfo μ S U V (signal Y X) =
      ENNReal.ofReal (cmi (White.H μ X) (truth U) (truth S ∪ Y.read) (truth V)) := by
  have hsu : Disjoint S (U \ S) := Finset.disjoint_left.mpr fun _ h h' =>
    (Finset.mem_sdiff.mp h').2 h
  have hsv : Disjoint S (V \ S) := Finset.disjoint_left.mpr fun _ h h' =>
    (Finset.mem_sdiff.mp h').2 h
  refine (trim_eq μ S U V (measurable_signal Y X)).trans ?_
  rw [trueInfo_eq X hμ hS (Finset.sdiff_subset.trans hU) (Finset.sdiff_subset.trans hV)
    hY hsu hsv (huv.mono Finset.sdiff_subset Finset.sdiff_subset),trim_cost]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse.Register
end
