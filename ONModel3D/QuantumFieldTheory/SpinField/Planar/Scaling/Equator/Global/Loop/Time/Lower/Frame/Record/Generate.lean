module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Omit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Omit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Side

/-! Commutation with one-sided restrictions along a measurable reading extends to all joint events. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open MeasureTheory MeasurableSpace
open Planar.Recovery.Plane.Arm.Product

theorem commute_sides {Y κ C X : Type*} [MeasurableSpace Y] [MeasurableSpace C] [MeasurableSpace X]
    [Fintype κ] [Nonempty κ] (ν : Measure Y) (φ : Y → C × (κ → X)) (hφ : Measurable φ)
    (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
    (h : ∀ (k : κ) (s : Set (C × X)) (hs : MeasurableSet s),
      Commute T (cut ν ((fun y => ((φ y).1,(φ y).2 k)) ⁻¹' s)
        (((measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)).comp hφ) hs)))
    (S : Set (C × (κ → X))) (hS : MeasurableSet S) : Commute T (cut ν (φ ⁻¹' S) (hφ hS)) := by
  classical
  let N (i : κ) := MeasurableSpace.comap (fun z : C × (κ → X) => (z.1, z.2 i)) inferInstance
  let P := piiUnionInter (fun i => {t | MeasurableSet[N i] t}) Set.univ
  have hgen : (inferInstance : MeasurableSpace (C × (κ → X))) = generateFrom P :=
    side_generate.trans (by
      simpa only [Set.mem_univ, iSup_pos] using
        (generateFrom_piiUnionInter_measurableSet N Set.univ).symm)
  have hpi : IsPiSystem P := isPiSystem_piiUnionInter _ (fun i => @isPiSystem_measurableSet _ (N i)) _
  have hm (i : κ) : N i ≤ (inferInstance : MeasurableSpace (C × (κ → X))) :=
    measurable_iff_comap_le.mp (measurable_side i)
  refine commute_preimage_generated ν hφ T hgen hpi ?_ S hS
  rintro _ ⟨a, _, U, hU, rfl⟩ ht
  have hF (i : κ) (hi : i ∈ a) : MeasurableSet (φ ⁻¹' U i) := hφ (hm i _ (hU i hi))
  have hC (i : κ) (hi : i ∈ a) : Commute T (cut ν (φ ⁻¹' U i) (hF i hi)) := by
    obtain ⟨v, hv, huv⟩ := measurableSet_comap.mp (hU i hi)
    have he : (fun y => ((φ y).1,(φ y).2 i)) ⁻¹' v = φ ⁻¹' U i := by
      rw [← huv]
      rfl
    rw [← cut_congr ν (hs := ((measurable_fst.prodMk ((measurable_pi_apply i).comp
      measurable_snd)).comp hφ) hv) (ht := hF i hi) he]
    exact h i v hv
  have he : φ ⁻¹' (⋂ i ∈ a, U i) = ⋂ i ∈ a, φ ⁻¹' U i := by simp only [Set.preimage_iInter]
  have hI : MeasurableSet (⋂ i ∈ a, φ ⁻¹' U i) := he ▸ hφ ht
  rw [cut_congr ν (hs := hφ ht) (ht := hI) he]
  exact commute_finset ν T (fun i => φ ⁻¹' U i) a hF hC hI

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
