module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Cut
import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Relative

/-! Finite angular partitions recover the conditional information of the physical marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard

open MeasureTheory InformationTheory Filter StatisticalMechanics UniqueCFT.Entropy
open Equator.Prior.Square (shannon site refine_limit)
open NonGaussian (betaChi)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read klDiv_eq_log)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi Layer.marginalEntropy)
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem shannon_limit (hν : IsFreeBoundaryState betaChi ν) (A : Finset Site) :
    Tendsto (fun k => shannon (encoded ν) (bits k A) + ∑ x ∈ A, site ν k x) atTop
      (𝓝 (Layer.marginalEntropy ν A)) := by
  have hW := resamplesWindow_of_gibbs (free_isGibbs hν) A
  have hm := (continuous_read (N := 2) A).measurable
  have : IsProbabilityMeasure (ν.toMeasure.map (read (N := 2) A)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hd : ν.toMeasure.map (read A) = (reference 2 A).withDensity
      (fun x => ENNReal.ofReal (windowDensity 2 A (betaChi,ν) x)) :=
    marginal_eq_withDensity hW
  have ha : ν.toMeasure.map (read A) ≪ reference 2 A := hd ▸ withDensity_absolutelyContinuous _ _
  have hf : klDiv (ν.toMeasure.map (read A)) (reference 2 A) ≠ ⊤ := by
    rw [klDiv_eq_log (windowDensity 2 A (betaChi,ν)).continuous (windowDensity_pos _ _ ) hd]
    exact ENNReal.ofReal_ne_top
  have hl := refine_limit ha (measurable_table A) (table_mono A) (table_full A)
  have ht := ((ENNReal.tendsto_toReal hf).comp hl).neg
  rw [← Equator.Prior.Volume.entropy_window hW]
  exact ht.congr fun k => (shannon_eq ha k).symm

theorem digit_limit (hν : IsFreeBoundaryState betaChi ν) {J U V : Finset Site}
    (hJU : Disjoint J U) (hJV : Disjoint J V) (hUV : Disjoint U V) :
    Tendsto (fun k => UniqueCFT.Entropy.cmi (shannon (encoded ν)) (bits k U) (bits k J) (bits k V))
      atTop (𝓝 (Layer.cmi ν J U V)) := by
  have h := (((shannon_limit hν (J ∪ U)).add (shannon_limit hν (J ∪ V))).sub
    (shannon_limit hν (J ∪ U ∪ V))).sub (shannon_limit hν J)
  refine h.congr fun k => ?_
  rw [UniqueCFT.Entropy.cmi, Finset.union_comm (bits k U) (bits k J), ← bits_union, ← bits_union,
    ← bits_union]
  rw [Finset.sum_union hJU, Finset.sum_union hJV,
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hJV,hUV⟩), Finset.sum_union hJU]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard
end
