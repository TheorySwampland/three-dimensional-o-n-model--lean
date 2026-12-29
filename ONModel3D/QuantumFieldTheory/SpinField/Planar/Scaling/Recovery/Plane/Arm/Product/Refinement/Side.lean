module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Refinement.Side.Closure
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Side

/-! An intertwiner for all individual side records also intertwines the joint record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory MeasurableSpace

variable {I C X Y : Type*} [Fintype I] [Nonempty I]
variable [MeasurableSpace C] [MeasurableSpace X] [MeasurableSpace Y]

theorem Chart.intertwine_all (q : Chart I C X) (ν : Measure Y)
    (φ : Y → C × (I → X)) (hφ : Measurable φ) (T : q.space →L[ℂ] Lp ℂ 2 ν)
    (h : ∀ (i : I) (s : Set (C × X)) (hs : MeasurableSet s),
      T.comp (q.side i s hs) = (cut ν ((fun z => ((φ z).1, (φ z).2 i)) ⁻¹' s)
        (((measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)).comp hφ) hs)).comp T)
    (S : Set (C × (I → X))) (hs : MeasurableSet S) :
    T.comp (cut q.law S hs) = (cut ν (φ ⁻¹' S) (hφ hs)).comp T := by
  classical
  let M (i : I) := MeasurableSpace.comap (fun z : C × (I → X) => (z.1, z.2 i)) inferInstance
  let P := piiUnionInter (fun i => {t | MeasurableSet[M i] t}) Set.univ
  have hgen : (inferInstance : MeasurableSpace (C × (I → X))) = generateFrom P :=
    side_generate.trans (by
      simpa only [Set.mem_univ, iSup_pos] using
        (generateFrom_piiUnionInter_measurableSet M Set.univ).symm)
  have hpi : IsPiSystem P := isPiSystem_piiUnionInter _ (fun i => @isPiSystem_measurableSet _ (M i)) _
  have hm (i : I) : M i ≤ (inferInstance : MeasurableSpace (C × (I → X))) :=
    measurable_iff_comap_le.mp (measurable_side i)
  refine intertwine_generated hφ T hgen hpi ?_ S hs
  rintro _ ⟨a, _, U, hU, rfl⟩ ht
  have hF (i : I) (hi : i ∈ a) : MeasurableSet (U i) := hm i _ (hU i hi)
  have hC (i : I) (hi : i ∈ a) : T.comp (cut q.law (U i) (hF i hi)) =
      (cut ν (φ ⁻¹' U i) (hφ (hF i hi))).comp T := by
    obtain ⟨v, hv, huv⟩ := measurableSet_comap.mp (hU i hi)
    have hcut := cut_congr q.law (hs := measurable_side i hv) (ht := hF i hi) huv
    have hpull := cut_congr ν (hs := hφ (measurable_side i hv)) (ht := hφ (hF i hi))
      (congrArg (fun s => φ ⁻¹' s) huv)
    rw [← hcut, ← hpull]
    exact h i v hv
  exact intertwine_finset hφ T U a hF hC ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
